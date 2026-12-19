import OZDI_asym.FixedOdd

/-! The cutoff admits quadratics, and weights above the first layer are at least Xr. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

theorem cap_two (n : ℕ) (hn : 20 ≤ n) : 2 ≤ degreeCap n := by
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : (5 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    calc
      (5 / 2 : ℝ) ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ = Real.log ((2 : ℝ) ^ 4) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hl0 : 0 < Real.log (n : ℝ) := by linarith
  have hc : ⌈2 * (n : ℝ) / Real.log (n : ℝ)⌉₊ ≤ n - 2 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hl0).mpr
    calc
      2 * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (5 / 2) := by
        rw [Nat.cast_sub (show 2 ≤ n by omega)]
        norm_num
        linarith
      _ ≤ ((n - 2 : ℕ) : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  unfold degreeCap
  omega

theorem weight_cases (X r : ℝ) (hr : 1 < r) (hrX : r ≤ X) (d : Fin 2 →₀ ℕ) :
    weight X r d ≤ 1 ∨ weight X r d = X ∨ X * r ≤ weight X r d := by
  have hX : 1 ≤ X := hr.le.trans hrX
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  by_cases h1 : d 1 = 0
  · by_cases h0 : deg2 d = 0
    · exact Or.inl (by simp [weight, h0, h1])
    by_cases hlin : deg2 d = 1
    · exact Or.inr (Or.inl (by simp [weight, hlin, h1]))
    refine Or.inr (Or.inr ?_)
    calc
      X * r ≤ X * X := mul_le_mul_of_nonneg_left hrX hX0
      _ = X ^ 2 := (pow_two X).symm
      _ ≤ X ^ deg2 d := pow_le_pow_right₀ hX (by omega)
      _ = weight X r d := by simp [weight, h1]
  · have hd : deg2 d ≠ 0 := by
      unfold deg2
      omega
    refine Or.inr (Or.inr ?_)
    unfold weight
    exact mul_le_mul (le_self_pow₀ hX hd) (le_self_pow₀ hr.le h1)
      (zero_le_one.trans hr.le) (pow_nonneg hX0 _)

end Secondgen.Admission.FixedOdd

end
