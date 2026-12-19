import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Logarithmic moments used by the fixed-odd derivative estimates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Secondgen.Admission.FixedOdd

def kernel (n k : ℕ) (t : ℝ) : ℝ := Real.log t ^ n / t ^ (k + 1)

theorem kernel_continuous (n k : ℕ) : ContinuousOn (kernel n k) (Ici 1) := by
  intro t ht
  have ht' : t ≠ 0 := (lt_of_lt_of_le zero_lt_one (show 1 ≤ t from ht)).ne'
  have hn : ContinuousAt (fun x : ℝ => Real.log x ^ n) t :=
    (Real.continuousAt_log ht').pow n
  have hd := continuousAt_pow t (k + 1)
  exact (hn.div hd (pow_ne_zero _ ht')).continuousWithinAt

/-- Substitute `y = log t` and then `u = k * y` in Euler's integral. -/
theorem moment_integral (n k : ℕ) (hk : 0 < k) :
    (∫ t in Ioi (1 : ℝ), kernel n k t) = (n.factorial : ℝ) / (k : ℝ) ^ (n + 1) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let g : ℝ → ℝ := fun u => Real.exp (-u) * u ^ n
  have hg : (∫ u in Ioi (0 : ℝ), g u) = (n.factorial : ℝ) := by
    have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa only [g, add_sub_cancel_right, Real.rpow_natCast] using
      ((Real.Gamma_eq_integral hs).symm.trans (Real.Gamma_nat_eq_factorial n))
  have hchange : (k : ℝ) ^ n * (∫ t in Ioi (1 : ℝ), kernel n k t) =
      (k : ℝ)⁻¹ * (n.factorial : ℝ) := by
    calc
      _ = ∫ t in Ioi (1 : ℝ), (k : ℝ) ^ n * kernel n k t := by rw [integral_const_mul]
      _ = ∫ t in Ioi (1 : ℝ), t⁻¹ • g ((k : ℝ) * Real.log t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht' : 0 < t := lt_trans zero_lt_one (show 1 < t from ht)
        dsimp only [kernel, g]
        rw [smul_eq_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht', mul_pow,
          pow_succ t k, div_eq_mul_inv, mul_inv_rev]
        ac_rfl
      _ = ∫ y in Ioi (Real.log 1), g ((k : ℝ) * y) :=
        integral_comp_log_Ioi (fun y => g ((k : ℝ) * y)) zero_lt_one
      _ = _ := by
        rw [Real.log_one, integral_comp_mul_left_Ioi g 0 hk', mul_zero, hg, smul_eq_mul]
  apply (eq_div_iff (pow_ne_zero _ hk'.ne')).mpr
  calc
    _ = ((k : ℝ) ^ n * (∫ t in Ioi (1 : ℝ), kernel n k t)) * (k : ℝ) := by
      rw [pow_succ (k : ℝ) n]
      ac_rfl
    _ = _ := by
      rw [hchange, mul_comm _ (k : ℝ), ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]

/-- The value above is nonzero, so the Bochner integral cannot be undefined. -/
theorem kernel_integrable (n k : ℕ) (hk : 0 < k) :
    IntegrableOn (kernel n k) (Ioi 1) := by
  unfold IntegrableOn
  apply Integrable.of_integral_ne_zero
  rw [moment_integral n k hk]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne'))

theorem moment_limit (n k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..((N : ℝ) + 1), kernel n k t)
      atTop (𝓝 ((n.factorial : ℝ) / (k : ℝ) ^ (n + 1))) := by
  have hb : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  rw [← moment_integral n k hk]
  exact intervalIntegral_tendsto_integral_Ioi 1 (kernel_integrable n k hk) hb

end Secondgen.Admission.FixedOdd

end
