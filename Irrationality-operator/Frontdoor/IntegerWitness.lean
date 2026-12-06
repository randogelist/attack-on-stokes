import Intermediate.Edge01
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FRONTDOOR: quadratic integer witnesses

Prepared source candidate; not natively compiled in this work batch.

The irrationality conclusion uses the existing project endpoint
`IrrationalityOperator.Intermediate.E01_integer_form_soundness` from
`Intermediate.Edge01`. The conversion below supplies that endpoint's
`SmallIntegerForms` input directly and does not depend on the unverified
`Intermediate.FrontierWitness` candidate module.
-/

namespace NumberTheory.Frontdoor

/-- Positive integer linear forms with the uniform FRONTDOOR residual bound. -/
def QuadraticWitness (x : ℝ) : Prop :=
  ∃ (p q : ℕ → ℤ), ∀ n : ℕ,
    0 < (q n : ℝ) * x - (p n : ℝ) ∧
      (q n : ℝ) * x - (p n : ℝ) ≤ 2 / ((n : ℝ) + 3)^2

/-- The explicit quadratic witness implies irrationality through the existing
integer-form soundness theorem; irrationality is not an input. -/
theorem irrational_of_quadraticWitness {x : ℝ}
    (h : QuadraticWitness x) : Irrational x := by
  obtain ⟨p, q, hpq⟩ := h
  apply IrrationalityOperator.Intermediate.E01_integer_form_soundness x
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) / ε)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnquad : (n : ℝ) < ((n : ℝ) + 3)^2 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have htwo : (2 : ℝ) < (n : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hn
  have hquad : (2 : ℝ) < ε * ((n : ℝ) + 3)^2 := by
    have hm := mul_lt_mul_of_pos_left hnquad hε
    nlinarith only [htwo, hm]
  have hden : 0 < ((n : ℝ) + 3)^2 := by positivity
  refine ⟨p n, q n, (hpq n).1, ?_⟩
  exact (hpq n).2.trans_lt ((div_lt_iff₀ hden).2 hquad)

end NumberTheory.Frontdoor
