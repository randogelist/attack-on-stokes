import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Laplace transform of a single heat shell

For real s > -1, integrate the Bessel series on the positive time axis.
Termwise integration is justified by summability of the integrals of the
norms. At s = 0 the result gives the unit mass of the shell in t.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Set MeasureTheory

private theorem gamma_moment {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(r * t))) =
      (1 / r) ^ (k + 1) * (k.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  exact h

private theorem gamma_integrable {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(r * t))) (Ioi 0) := by
  unfold IntegrableOn
  apply Integrable.of_integral_ne_zero
  rw [gamma_moment hr]
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

private theorem integrate_positive_series {F : ℕ → ℝ → ℝ} {a : ℝ}
    (hi : ∀ q, IntegrableOn (F q) (Ioi 0))
    (hn : ∀ q t, 0 < t → 0 ≤ F q t)
    (hs : HasSum (fun q => ∫ t : ℝ in Ioi 0, F q t) a) :
    (∫ t : ℝ in Ioi 0, ∑' q, F q t) = a := by
  have hnorm : (fun q => ∫ t : ℝ in Ioi 0, ‖F q t‖) =
      (fun q => ∫ t : ℝ in Ioi 0, F q t) := by
    funext q
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => Real.norm_of_nonneg (hn q t ht))
  have hs' : Summable (fun q => ∫ t : ℝ in Ioi 0, ‖F q t‖) := by
    rw [hnorm]
    exact hs.summable
  exact (integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) hi hs').symm.trans hs.tsum_eq

private def dampedTerm (s y : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  (Real.exp (-y) * y ^ q / ((q.factorial : ℝ) * ((q + 1).factorial : ℝ))) *
    (t ^ (q + 1) * Real.exp (-((1 + s) * t)))

private theorem dampedTerm_sum (s y t : ℝ) :
    (∑' q, dampedTerm s y q t) = kernel t y * Real.exp (-(s * t)) := by
  unfold kernel
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun q => ?_
  unfold dampedTerm kernelTerm
  rw [show -((1 + s) * t) = -t + -(s * t) by ring, Real.exp_add,
    sub_eq_add_neg (-t) y, Real.exp_add, mul_pow, pow_succ]
  ring

private theorem dampedTerm_integral {s : ℝ} (hs : 0 < 1 + s) (y : ℝ) (q : ℕ) :
    (∫ t : ℝ in Ioi 0, dampedTerm s y q t) =
      Real.exp (-y) * (1 / (1 + s)) ^ 2 *
        ((y * (1 / (1 + s))) ^ q / (q.factorial : ℝ)) := by
  have hfac : ((q + 1).factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (q + 1)) : (0 : ℝ) < _).ne'
  unfold dampedTerm
  rw [integral_const_mul, gamma_moment hs, div_mul_eq_div_div,
    mul_comm ((1 / (1 + s)) ^ (q + 1 + 1)), ← mul_assoc, div_mul_cancel₀ _ hfac,
    mul_pow y, pow_succ (1 / (1 + s)) (q + 1), pow_succ (1 / (1 + s)) q]
  ring

private theorem exp_series (x : ℝ) :
    HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The factor 1/(1+s)² comes from the first moment in time in dimension four. -/
theorem kernel_laplace {s y : ℝ} (hs : -1 < s) (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioi 0, kernel t y * Real.exp (-(s * t))) =
      (1 / (1 + s)) ^ 2 * Real.exp (-(y * (s / (1 + s)))) := by
  have hr : 0 < 1 + s := by linarith
  simp_rw [← dampedTerm_sum]
  apply integrate_positive_series (F := dampedTerm s y)
  · intro q
    exact Integrable.const_mul (gamma_integrable hr (q + 1)) _
  · intro q t ht
    unfold dampedTerm
    positivity
  · have he : Real.exp (-y) * (1 / (1 + s)) ^ 2 * Real.exp (y * (1 / (1 + s))) =
        (1 / (1 + s)) ^ 2 * Real.exp (-(y * (s / (1 + s)))) := by
      rw [mul_comm (Real.exp (-y)), mul_assoc, ← Real.exp_add]
      have h : -y + y * (1 / (1 + s)) = -(y * (s / (1 + s))) := by
        field_simp
        <;> ring
      rw [h]
    simp_rw [dampedTerm_integral hr]
    rw [← he]
    exact (exp_series (y * (1 / (1 + s)))).mul_left (Real.exp (-y) * (1 / (1 + s)) ^ 2)

theorem kernel_mass {y : ℝ} (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioi 0, kernel t y) = 1 := by
  simpa using kernel_laplace (s := 0) (by norm_num) hy

theorem kernel_integrable {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => kernel t y) (Ioi 0) :=
  integrable_of_integral_eq_one (kernel_mass hy)

private def spatialTerm (t : ℝ) (q : ℕ) (y : ℝ) : ℝ :=
  (Real.exp (-t) * t ^ (q + 1) / (((q + 1).factorial : ℝ) * (q.factorial : ℝ))) *
    (y ^ q * Real.exp (-((1 : ℝ) * y)))

/-- In the spatial variable the mass loses the constant term. This is the
normalization used to compute the prime-square bias in §103.2. -/
theorem kernel_spatial_mass {t : ℝ} (ht : 0 ≤ t) :
    (∫ y : ℝ in Ioi 0, kernel t y) = 1 - Real.exp (-t) := by
  have heq : ∀ y, kernel t y = ∑' q, spatialTerm t q y := by
    intro y
    unfold kernel
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    unfold kernelTerm spatialTerm
    rw [sub_eq_add_neg, Real.exp_add, mul_pow, pow_succ, one_mul,
      mul_comm (((q + 1).factorial : ℝ)) (q.factorial : ℝ)]
    ring
  simp_rw [heq]
  apply integrate_positive_series (F := spatialTerm t)
  · intro q
    exact Integrable.const_mul (gamma_integrable zero_lt_one q) _
  · intro q y hy
    unfold spatialTerm
    positivity
  · have heval : ∀ q : ℕ, (∫ y : ℝ in Ioi 0, spatialTerm t q y) =
        Real.exp (-t) * (t ^ (q + 1) / ((q + 1).factorial : ℝ)) := by
      intro q
      have h : (q.factorial : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.factorial_pos q) : (0 : ℝ) < _).ne'
      unfold spatialTerm
      rw [integral_const_mul, gamma_moment zero_lt_one, div_one, one_pow, one_mul,
        div_mul_eq_div_div, div_mul_cancel₀ _ h]
      ring
    have htail : HasSum (fun q : ℕ => t ^ (q + 1) / ((q + 1).factorial : ℝ))
        (Real.exp t - 1) := by
      simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        using (hasSum_nat_add_iff' 1).mpr (exp_series t)
    have hs := htail.mul_left (Real.exp (-t))
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hs
    simp_rw [heval]
    exact hs

end Secondgen.Admission.OddURH.RadialHeat

#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_laplace
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_mass
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_integrable
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_spatial_mass

end
