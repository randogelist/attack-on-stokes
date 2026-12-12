import KTheta6N.Spine.S2Values

/-!
Candidate proof of the denominator binomial identity. The argument works for
arbitrary rational evaluation points and does not assume any prime bounds.
This file has not been checked by Lean in this environment.
-/

open Polynomial Finset

namespace KTheta.SmallStep3.Denomial

noncomputable section

/-- Increasing both the degree and the evaluation point by one exposes the
leading factor of a falling factorial. -/
theorem desc_eval_shift_succ (n : ℕ) (x : ℚ) :
    (descPochhammer ℚ (n + 1)).eval ((n : ℚ) + 1 + x) =
      ((n : ℚ) + 1 + x) * (descPochhammer ℚ n).eval ((n : ℚ) + x) := by
  rw [descPochhammer_succ_left]
  simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]
  congr 1 <;> ring

/-- The denominator is the product of the two conjugate falling factorials. -/
theorem denominator_falling_factorials (n : ℕ) (x : ℚ) :
    (Apery.D n).eval (-(x ^ 2)) =
      (descPochhammer ℚ n).eval ((n : ℚ) + x) *
      (descPochhammer ℚ n).eval ((n : ℚ) - x) := by
  induction n with
  | zero => simp [Apery.eval_D]
  | succ n ih =>
    have hD : (Apery.D (n + 1)).eval (-(x ^ 2)) =
        (Apery.D n).eval (-(x ^ 2)) * (-(x ^ 2) + ((n : ℚ) + 1) ^ 2) := by
      simp only [Apery.eval_D]
      rw [Finset.prod_Icc_succ_top (by omega)]
      push_cast <;> ring
    have hplus : (descPochhammer ℚ (n + 1)).eval (((n + 1 : ℕ) : ℚ) + x) =
        ((n : ℚ) + 1 + x) * (descPochhammer ℚ n).eval ((n : ℚ) + x) := by
      simpa only [Nat.cast_add, Nat.cast_one] using desc_eval_shift_succ n x
    have hminus : (descPochhammer ℚ (n + 1)).eval (((n + 1 : ℕ) : ℚ) - x) =
        ((n : ℚ) + 1 - x) * (descPochhammer ℚ n).eval ((n : ℚ) - x) := by
      simpa only [Nat.cast_add, Nat.cast_one, sub_eq_add_neg] using desc_eval_shift_succ n (-x)
    rw [hD, hplus, hminus, ih]
    ring

/-- The exact denominator obligation appearing in the small-prime bridge. -/
theorem denominatorBinomial (n a : ℕ) :
    KTheta.SmallStep2.Values.DenominatorBinomial n a := by
  unfold KTheta.SmallStep2.Values.DenominatorBinomial
    KTheta.SmallStep2.Values.normalizedD
  rw [KTheta.NormMiddle.D_eq]
  simp only [Apery.bin, eval_mul, eval_C, Int.cast_add, Int.cast_sub,
    Int.cast_natCast]
  rw [denominator_falling_factorials]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

end
end KTheta.SmallStep3.Denomial
