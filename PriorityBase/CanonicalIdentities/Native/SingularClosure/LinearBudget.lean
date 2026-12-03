import SingularClosure.IntegratingFactorCalculus
-- CriticalInvariant differentiates the squared energy using HasDerivAt.fun_pow.
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A variable-coefficient energy estimate for the high-order bootstrap. -/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SingularClosure

theorem linear_dissipation_integrating_factor_antitone
    {y z d a : ℝ → ℝ} {ν T : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (hy : ContinuousOn y (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (ha : ContinuousOn a (Icc 0 T))
    (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (d t) t)
    (hlinear : ∀ t ∈ Ioo 0 T, d t + ν * (z t) ^ 2 ≤ a t * y t) :
    AntitoneOn
      (fun t : ℝ =>
        (y t + ν * ∫ s in (0 : ℝ)..t, (z s) ^ 2) *
          Real.exp (-(∫ s in (0 : ℝ)..t, a s))) (Icc 0 T) := by
  let Z : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (z s) ^ 2
  have hZc : ContinuousOn Z (Icc 0 T) :=
    IntegratingFactor.primitive_continuousOn hT ((hz.pow 2).intervalIntegrable_of_Icc hT)
  apply IntegratingFactor.antitone_weighted (d := fun t => d t + ν * (z t) ^ 2)
    hT (hy.add (continuousOn_const.mul hZc)) ha
  · intro t ht
    have hZd : HasDerivAt Z ((z t) ^ 2) t := IntegratingFactor.primitive_hasDerivAt (hz.pow 2) ht
    exact (hderiv t ht).add (hZd.const_mul ν)
  · intro t ht
    have hZ : 0 ≤ Z t :=
      intervalIntegral.integral_nonneg_of_forall ht.1.le fun s => sq_nonneg (z s)
    have hcorr := mul_nonneg (ha_nonneg t ⟨ht.1.le, ht.2.le⟩) (mul_nonneg hν hZ)
    exact sub_nonpos.mp (IntegratingFactor.corrected_rate_nonpos (hlinear t ht) hcorr)

theorem LINEAR_ENERGY_OF_COEFFICIENT_BUDGET
    {y z d a : ℝ → ℝ} {ν T M y₀ : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (ha : ContinuousOn a (Icc 0 T))
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (h_initial : y 0 ≤ y₀)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (d t) t)
    (hlinear : ∀ t ∈ Ioo 0 T, d t + ν * (z t) ^ 2 ≤ a t * y t)
    (hbudget : (∫ s in (0 : ℝ)..T, a s) ≤ M) :
    ∀ t ∈ Icc 0 T,
      y t + ν * (∫ s in (0 : ℝ)..t, (z s) ^ 2) ≤ y₀ * Real.exp M := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hy₀ : 0 ≤ y₀ := (hy_nonneg 0 hzero).trans h_initial
  have hanti := linear_dissipation_integrating_factor_antitone
    hT hν hy hz ha ha_nonneg hderiv hlinear
  have hi : IntervalIntegrable a volume 0 T := ha.intervalIntegrable_of_Icc hT
  intro t ht
  let A : ℝ := ∫ s in (0 : ℝ)..t, a s
  let Q : ℝ := y t + ν * (∫ s in (0 : ℝ)..t, (z s) ^ 2)
  have hfactor : Q * Real.exp (-A) ≤ y₀ := by
    have h := hanti hzero ht ht.1
    have h' : Q * Real.exp (-A) ≤ y 0 := by
      simpa only [A, Q, intervalIntegral.integral_same, mul_zero,
        add_zero, neg_zero, Real.exp_zero, mul_one] using h
    exact h'.trans h_initial
  have hQ : Q ≤ y₀ * Real.exp A := IntegratingFactor.remove_weight hfactor
  have hA : A ≤ M := by
    have hmono : (∫ s in (0 : ℝ)..t, a s) ≤ ∫ s in (0 : ℝ)..T, a s := by
      apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _ hi
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ha_nonneg s ⟨hs.1.le, hs.2⟩
    exact hmono.trans hbudget
  exact hQ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) hy₀)

end SingularClosure
