import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# E03: finite composition of logarithmic factor budgets

Standalone candidate prepared by static inspection against Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` for Lean 4.33.
No assistant-local Lean, Lake, or kernel execution was used.

This module proves a finite implication. It supplies no analytic estimate,
arithmetic factor bound, or cofinal sequence of inputs.
-/

namespace Zeta7Spine.FactorBudget

/-- Positive factors with a sufficient logarithmic margin give a finite
positive value bounded by the requested quadratic exponential. -/
theorem contraction_of_log_bounds
    (k : ℕ) {f L v A B c : ℝ}
    (hf : 0 < f) (hL : 0 < L) (hv : v = f * L)
    (hf_log : Real.log f ≤ -A * (k : ℝ) ^ (2 : ℕ))
    (hL_log : Real.log L ≤ B * (k : ℝ) ^ (2 : ℕ))
    (hmargin : c ≤ A - B) :
    0 < v ∧ v ≤ Real.exp (-c * (k : ℝ) ^ (2 : ℕ)) := by
  have hv_pos : 0 < v := by
    rw [hv]
    exact mul_pos hf hL
  have hcoefficient : -A + B ≤ -c := by
    linarith only [hmargin]
  have hv_log : Real.log v ≤ -c * (k : ℝ) ^ (2 : ℕ) := by
    calc
      Real.log v = Real.log f + Real.log L := by
        rw [hv, Real.log_mul hf.ne' hL.ne']
      _ ≤ -A * (k : ℝ) ^ (2 : ℕ) + B * (k : ℝ) ^ (2 : ℕ) :=
        add_le_add hf_log hL_log
      _ = (-A + B) * (k : ℝ) ^ (2 : ℕ) :=
        (add_mul (-A) B ((k : ℝ) ^ (2 : ℕ))).symm
      _ ≤ -c * (k : ℝ) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg (k : ℝ))
  exact ⟨hv_pos, (Real.log_le_iff_le_exp hv_pos).mp hv_log⟩

end Zeta7Spine.FactorBudget
