import SingularClosure.IntegratingFactor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar comparison by an integrating factor on a closed interval. -/

open Set MeasureTheory
open scoped Interval

namespace SingularClosure.IntegratingFactor

/-- Continuity of the primitive up to both endpoints only requires integrability. -/
theorem primitive_continuousOn
    {f : ℝ → ℝ} {s T : ℝ} (hst : s ≤ T)
    (hf : IntervalIntegrable f volume s T) :
    ContinuousOn (fun t : ℝ => ∫ r in s..t, f r) (Icc s T) := by
  simpa only [uIcc_of_le hst] using
    (intervalIntegral.continuousOn_primitive_interval' hf
      (left_mem_uIcc : s ∈ uIcc s T))

/-- On the interior, continuity of the integrand identifies the derivative. -/
theorem primitive_hasDerivAt
    {f : ℝ → ℝ} {s T t : ℝ}
    (hf : ContinuousOn f (Icc s T)) (ht : t ∈ Ioo s T) :
    HasDerivAt (fun x : ℝ => ∫ r in s..x, f r) (f t) t := by
  have hi : IntervalIntegrable f volume s t :=
    (hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter f (nhds t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hf.mono Ioo_subset_Icc_self) t ht
  exact intervalIntegral.integral_hasDerivAt_right hi hm
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- A differential upper bound on the open interval makes the weighted energy
antitone on the closed interval. The coefficient may have either sign. -/
theorem antitone_weighted {y d a : ℝ → ℝ} {s T : ℝ} (hst : s ≤ T)
    (hy : ContinuousOn y (Icc s T)) (ha : ContinuousOn a (Icc s T))
    (hderiv : ∀ t ∈ Ioo s T, HasDerivAt y (d t) t)
    (hbound : ∀ t ∈ Ioo s T, d t ≤ a t * y t) :
    AntitoneOn (fun t => y t * Real.exp (-(∫ r in s..t, a r))) (Icc s T) := by
  let A : ℝ → ℝ := fun t => ∫ r in s..t, a r
  let F : ℝ → ℝ := fun t => y t * Real.exp (-A t)
  have hA : ContinuousOn A (Icc s T) :=
    primitive_continuousOn hst (ha.intervalIntegrable_of_Icc hst)
  have hF : ContinuousOn F (Icc s T) :=
    hy.mul (Real.continuous_exp.comp_continuousOn hA.neg)
  have hFd (t : ℝ) (ht : t ∈ Ioo s T) :
      HasDerivAt F ((d t - a t * y t) * Real.exp (-A t)) t := by
    have hAd : HasDerivAt A (a t) t := primitive_hasDerivAt ha ht
    have raw : HasDerivAt F
        (d t * Real.exp (-A t) + y t * (Real.exp (-A t) * (-a t))) t :=
      (hderiv t ht).mul hAd.neg.exp
    rwa [derivative] at raw
  apply antitoneOn_of_deriv_nonpos (convex_Icc s T) hF
  · intro t ht
    rw [interior_Icc] at ht
    exact (hFd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hFd t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound t ht)) (Real.exp_pos _).le

/-- Cancel the strictly positive integrating factor, independently of the
sign of the energy or its upper bound. -/
theorem remove_weight {energy bound A : ℝ} (h : energy * Real.exp (-A) ≤ bound) :
    energy ≤ bound * Real.exp A := by
  calc
    energy = (energy * Real.exp (-A)) * Real.exp A := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

end SingularClosure.IntegratingFactor
