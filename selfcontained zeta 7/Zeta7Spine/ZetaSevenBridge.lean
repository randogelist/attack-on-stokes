import Zeta7Spine.PolynomialBridge
import Zeta7Spine.SquareBudgetBridge
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# B03: the conditional square-budget endpoint for Mathlib's zeta(7)

This module composes the published polynomial-decay and square-budget
bridges at the real part of `riemannZeta (7 : ℂ)`. The integer polynomial
family, its degree bound, its exact factorization at this target, the
eventual analytic estimate, and the cofinal integer square budgets are
explicit theorem inputs. No such family or bounds are constructed here.

Prepared source and static inspection only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed. Intended
environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.ZetaSevenBridge

/-- An explicitly supplied polynomial family for the actual zeta-seven
target proves irrationality if its analytic factor satisfies the stated
eventual bound and its integer factor satisfies cofinal square budgets.
All construction and estimate obligations remain theorem hypotheses. -/
theorem zeta7_irrational_of_cofinal_square_budgets
    (Q : ℕ → ℤ[X]) (f : ℕ → ℝ) (L : ℕ → ℕ)
    (hdegree : ∀ k : ℕ, (Q k).natDegree ≤ k)
    (hf : ∀ k : ℕ, 0 < f k)
    (hL : ∀ k : ℕ, 0 < L k)
    (hvalue : ∀ k : ℕ,
      PolynomialLattice.realEval (Q k) (riemannZeta (7 : ℂ)).re =
        f k * (L k : ℝ))
    (hanalytic : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (f k) ≤
        -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
          (k : ℝ) ^ (2 : ℕ))
    (hbudget : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      (L k) ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ))) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  have hdecay := SquareBudgetBridge.cofinal_decay_of_square_budgets
    f (fun k : ℕ =>
      PolynomialLattice.realEval (Q k) (riemannZeta (7 : ℂ)).re)
    L hf hL hvalue hanalytic hbudget
  apply PolynomialBridge.irrational_of_cofinal_quadratic_decay
    (riemannZeta (7 : ℂ)).re ((4837 : ℝ) / 1296000)
    SquareBudget.half_margin_pos
  intro N
  obtain ⟨k, hk, hpos, hupper⟩ := hdecay N
  exact ⟨k, hk, Q k, hdegree k, hpos, hupper⟩

end Zeta7Spine.ZetaSevenBridge
