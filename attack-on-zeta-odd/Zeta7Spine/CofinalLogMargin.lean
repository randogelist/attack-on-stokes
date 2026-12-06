import Zeta7Spine.FactorBudget

/-!
# Cofinal strict logarithmic margins

This edge uses the already-published finite factor-budget lemma. An eventual
analytic upper bound with arbitrary positive slack and a cofinal arithmetic
logarithmic margin give positive quadratic exponential decay.

The arithmetic input is a strict logarithmic budget. No integer square
budget is substituted for it. The analytic estimate, positive factors,
exact factorization, and cofinal arithmetic supply remain explicit theorem
arguments. This file neither constructs a zeta-seven family nor concludes
irrationality; a later bridge may connect its output to the polynomial
lattice receiver.

Prepared for Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
Evidence: source preparation and static inspection only.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.CofinalLogMargin

/-- Quantified upper-asymptotic analytic control and one cofinal strict
arithmetic margin supply positive quadratic exponential decay on the same
cofinal indices. -/
theorem cofinal_decay_of_strict_log_budgets
    (f v : ℕ → ℝ) (L : ℕ → ℕ) (A δ : ℝ)
    (hδ : 0 < δ)
    (hf : ∀ k : ℕ, 0 < f k)
    (hL : ∀ k : ℕ, 0 < L k)
    (hv : ∀ k : ℕ, v k = f k * (L k : ℝ))
    (hanalytic : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log (f k) ≤ -(A - ε) * (k : ℝ) ^ (2 : ℕ))
    (hbudget : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      Real.log (L k : ℝ) ≤ (A - δ) * (k : ℝ) ^ (2 : ℕ)) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < v k ∧
      v k ≤ Real.exp (-((δ / 2) * (k : ℝ) ^ (2 : ℕ))) := by
  obtain ⟨threshold, hthreshold⟩ := hanalytic (δ / 2) (half_pos hδ)
  intro N
  obtain ⟨k, hk, hbudget_k⟩ := hbudget (max N threshold)
  have hN_k : N ≤ k := (le_max_left N threshold).trans hk
  have hthreshold_k : threshold ≤ k :=
    (le_max_right N threshold).trans hk
  have hL_real : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (hL k)
  have hmargin : δ / 2 ≤ (A - δ / 2) - (A - δ) := by
    linarith
  have hdecay := FactorBudget.contraction_of_log_bounds
    (k := k) (f := f k) (L := (L k : ℝ)) (v := v k)
    (A := A - δ / 2) (B := A - δ) (c := δ / 2)
    (hf k) hL_real (hv k) (hthreshold k hthreshold_k)
    hbudget_k hmargin
  refine ⟨k, hN_k, hdecay.1, ?_⟩
  simpa only [neg_mul] using hdecay.2

/-- Existential-margin form, matching a strict cofinal normalized-cost
provider. The output is ready for the generic polynomial-contraction
receiver after an exact polynomial evaluation identity is supplied. -/
theorem cofinal_decay_of_exists_strict_log_margin
    (f v : ℕ → ℝ) (L : ℕ → ℕ) (A : ℝ)
    (hf : ∀ k : ℕ, 0 < f k)
    (hL : ∀ k : ℕ, 0 < L k)
    (hv : ∀ k : ℕ, v k = f k * (L k : ℝ))
    (hanalytic : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log (f k) ≤ -(A - ε) * (k : ℝ) ^ (2 : ℕ))
    (hbudget : ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        Real.log (L k : ℝ) ≤ (A - δ) * (k : ℝ) ^ (2 : ℕ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < v k ∧
        v k ≤ Real.exp (-(c * (k : ℝ) ^ (2 : ℕ))) := by
  obtain ⟨δ, hδ, hbudgetδ⟩ := hbudget
  exact ⟨δ / 2, half_pos hδ,
    cofinal_decay_of_strict_log_budgets f v L A δ hδ
      hf hL hv hanalytic hbudgetδ⟩

end Zeta7Spine.CofinalLogMargin
