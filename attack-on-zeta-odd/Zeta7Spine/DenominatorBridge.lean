import Zeta7Spine.PolynomialBridge
import Zeta7Spine.SquareBudgetBridge

/-!
# B04: a finite square budget bounds a rational denominator

This bridge composes the published finite polynomial-exclusion and
square-budget endpoints. For a supplied integer polynomial and exact
factorization of its positive value, one square budget forces an
exponential lower bound on the denominator of any rational representation
of the target.

Prepared for Lean 4.33 and Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Evidence: prepared source and static inspection only.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.DenominatorBridge

/-- One finite square-budget certificate forces a lower bound on every
positive denominator representing the target. The representation need not
be reduced. -/
theorem denominator_lower_bound_of_square_budget
    (x : ℝ) (p : ℤ[X]) (a b : ℤ) (k L : ℕ) (f : ℝ)
    (hb : 0 < b) (hk : 0 < k) (hdegree : p.natDegree ≤ k)
    (hf : 0 < f) (hL : 0 < L)
    (hvalue : PolynomialLattice.realEval p x = f * (L : ℝ))
    (hf_log : Real.log f ≤
      -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
        (k : ℝ) ^ (2 : ℕ))
    (hbudget : L ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ)))
    (hrep : x = (a : ℝ) / (b : ℝ)) :
    Real.exp (((4837 : ℝ) / 1296000) * (k : ℝ)) ≤ (b : ℝ) := by
  obtain ⟨hpos, hupper⟩ :=
    SquareBudgetBridge.contraction_at_square_budget k L
      (f := f) (v := PolynomialLattice.realEval p x)
      hf hL hvalue hf_log hbudget
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  by_contra hden
  have hblt : (b : ℝ) <
      Real.exp (((4837 : ℝ) / 1296000) * (k : ℝ)) :=
    lt_of_not_ge hden
  have hlog : Real.log (b : ℝ) <
      ((4837 : ℝ) / 1296000) * (k : ℝ) :=
    (Real.log_lt_iff_lt_exp hbR).2 hblt
  exact
    (PolynomialBridge.ne_fraction_of_quadratic_decay x p a b k
      ((4837 : ℝ) / 1296000) hb hk hdegree hpos hupper hlog) hrep

end Zeta7Spine.DenominatorBridge
