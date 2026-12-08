import Zeta7Spine.FactorBudget
import Zeta7Spine.SquareBudget

/-!
# B02: composition of the finite square-budget edges

Static candidate targeting Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` for Lean 4.33.
No assistant-local Lean, Lake, or kernel execution was used.

The first theorem combines one analytic logarithmic estimate with one
integer square budget. The second combines an eventual analytic estimate
with an explicitly assumed cofinal supply of square budgets. It does not
construct either input.
-/

namespace Zeta7Spine.SquareBudgetBridge

/-- One square-budget index gives positive quadratic exponential decay
when the analytic factor has the stated logarithmic bound. -/
theorem contraction_at_square_budget
    (k L : ℕ) {f v : ℝ}
    (hf : 0 < f) (hL : 0 < L) (hv : v = f * (L : ℝ))
    (hf_log : Real.log f ≤
      -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
        (k : ℝ) ^ (2 : ℕ))
    (hbudget : L ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ))) :
    0 < v ∧ v ≤ Real.exp (-(((4837 : ℝ) / 1296000) *
      (k : ℝ) ^ (2 : ℕ))) := by
  have hL_real : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast hL
  have hL_log :
      Real.log (L : ℝ) ≤ ((1123 : ℝ) / 3240) *
        (k : ℝ) ^ (2 : ℕ) :=
    Zeta7Spine.SquareBudget.log_le_of_square_budget L k hL hbudget
  have hmargin :
      (4837 : ℝ) / 1296000 ≤
        ((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) -
          (1123 : ℝ) / 3240 :=
    le_of_eq Zeta7Spine.SquareBudget.half_margin_balance
  have hdecay := Zeta7Spine.FactorBudget.contraction_of_log_bounds
    (k := k) (f := f) (L := (L : ℝ)) (v := v)
    (A := (25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000)
    (B := (1123 : ℝ) / 3240) (c := (4837 : ℝ) / 1296000)
    hf hL_real hv hf_log hL_log hmargin
  simpa only [neg_mul] using hdecay

/-- An eventual analytic bound and a supplied cofinal family of integer
square budgets yield a cofinal family of positive exponentially small
real values. The supply of budgets remains an explicit hypothesis. -/
theorem cofinal_decay_of_square_budgets
    (f v : ℕ → ℝ) (L : ℕ → ℕ)
    (hf : ∀ k : ℕ, 0 < f k)
    (hL : ∀ k : ℕ, 0 < L k)
    (hv : ∀ k : ℕ, v k = f k * (L k : ℝ))
    (hanalytic : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (f k) ≤
        -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
          (k : ℝ) ^ (2 : ℕ))
    (hbudget : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      (L k) ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ))) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < v k ∧
      v k ≤ Real.exp (-(((4837 : ℝ) / 1296000) *
        (k : ℝ) ^ (2 : ℕ))) := by
  obtain ⟨threshold, hthreshold⟩ := hanalytic
  intro N
  obtain ⟨k, hk, hbudget_k⟩ := hbudget (max N threshold)
  have hN_k : N ≤ k := (le_max_left N threshold).trans hk
  have hthreshold_k : threshold ≤ k :=
    (le_max_right N threshold).trans hk
  have hdecay := contraction_at_square_budget k (L k)
    (hf k) (hL k) (hv k) (hthreshold k hthreshold_k) hbudget_k
  exact ⟨k, hN_k, hdecay⟩

end Zeta7Spine.SquareBudgetBridge
