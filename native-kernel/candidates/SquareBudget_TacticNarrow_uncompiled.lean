import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# E04: the finite integer square budget and its rational margin

Standalone candidate prepared by static inspection against Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` for Lean 4.33.
No assistant-local Lean, Lake, or kernel execution was used.

The integer square inequality is an input to the finite theorem. This
module neither supplies such inputs nor asserts that they occur cofinally.
-/

namespace Zeta7Spine.SquareBudget

/-- A pinned Mathlib logarithm bound implies the rational constant used
by the square-budget receiver. -/
theorem log_two_le_budget : Real.log (2 : ℝ) ≤ (1123 : ℝ) / 1620 := by
  exact le_trans Real.log_two_lt_d9.le (by norm_num)

/-- A positive integer satisfying one square budget has the corresponding
finite real logarithmic bound. -/
theorem log_le_of_square_budget
    (L k : ℕ) (hL : 0 < L)
    (hbudget : L ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ))) :
    Real.log (L : ℝ) ≤ ((1123 : ℝ) / 3240) * (k : ℝ) ^ (2 : ℕ) := by
  have hL_real : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast hL
  have hbudget_real :
      (L : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (k ^ (2 : ℕ)) := by
    exact_mod_cast hbudget
  have hlog :
      Real.log ((L : ℝ) ^ (2 : ℕ)) ≤
        Real.log ((2 : ℝ) ^ (k ^ (2 : ℕ))) :=
    Real.log_le_log (by positivity) hbudget_real
  have htwice :
      (2 : ℝ) * Real.log (L : ℝ) ≤
        (k : ℝ) ^ (2 : ℕ) * Real.log (2 : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat, Nat.cast_pow] using hlog
  have hscaled :
      (k : ℝ) ^ (2 : ℕ) * Real.log (2 : ℝ) ≤
        (k : ℝ) ^ (2 : ℕ) * ((1123 : ℝ) / 1620) :=
    mul_le_mul_of_nonneg_left log_two_le_budget (sq_nonneg (k : ℝ))
  have hbound :
      (2 : ℝ) * Real.log (L : ℝ) ≤
        (k : ℝ) ^ (2 : ℕ) * ((1123 : ℝ) / 1620) :=
    htwice.trans hscaled
  nlinarith only [hbound]

/-- The complete rational gap between the analytic allowance and the
finite square-budget coefficient. -/
theorem budget_margin :
    (25493 : ℝ) / 72000 - (1123 : ℝ) / 3240 =
      (4837 : ℝ) / 648000 := by
  norm_num

/-- The half-margin left after reserving the other half for eventual
analytic bounds. This is only an identity between finite constants. -/
theorem half_margin_balance :
    (4837 : ℝ) / 1296000 =
      ((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) -
        (1123 : ℝ) / 3240 := by
  norm_num

theorem half_margin_pos : (0 : ℝ) < (4837 : ℝ) / 1296000 := by
  norm_num

end Zeta7Spine.SquareBudget
