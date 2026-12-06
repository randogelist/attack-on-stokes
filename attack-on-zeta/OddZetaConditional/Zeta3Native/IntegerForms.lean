import Intermediate.Edge01
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer discreteness receiver for the native zeta-three assembly

The sequence interface is adapted from the saved Lean 4.33
`Zeta3Anchor/ArithmeticCriterion.lean`. Integer discreteness is supplied by
`IrrationalityOperator.Intermediate.E01_integer_form_soundness`, whose source
is retained in `Irrationality-operator/Intermediate/Edge01.lean` at
`6c7874a63b82270440443526f668a5d8ae8522a7`.

The coefficient adapter sends `A * x + B` to `q * x - p` with `p = -B` and
`q = A`. The final theorem accepts an eventual geometric bound, so no finite
prefix needs repair. This module has no project axioms or zeta-specific
analytic assumptions.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace Zeta3Native

/-- Positive integer linear forms cannot be arbitrarily small at a rational value. -/
theorem irrational_of_positive_small_integer_forms
    (x : ℝ) (L : ℕ → ℝ)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, L n < ε) :
    Irrational x := by
  apply IrrationalityOperator.Intermediate.E01_integer_form_soundness x
  intro ε hε
  obtain ⟨n, hn⟩ := hsmall ε hε
  obtain ⟨A, B, hAB⟩ := hinteger n
  refine ⟨-B, A, ?_⟩
  simpa only [Int.cast_neg, sub_neg_eq_add, ← hAB] using
    And.intro (hpositive n) hn

/-- An eventual geometric estimate is enough; finitely many early indices
do not enter the irrationality contradiction. -/
theorem irrational_of_eventually_geometric_integer_forms
    (x : ℝ) (L : ℕ → ℝ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hupper : ∀ᶠ n : ℕ in atTop, L n ≤ C * q ^ n) :
    Irrational x := by
  apply irrational_of_positive_small_integer_forms x L hpositive hinteger
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  have hsmall : ∀ᶠ n : ℕ in atTop, C * q ^ n < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn, hnsmall⟩ := (hupper.and hsmall).exists
  exact ⟨n, lt_of_le_of_lt hn hnsmall⟩

end Zeta3Native
