import Frontdoor.Definitions
import Mathlib.Analysis.SpecificLimits.Basic

/-! Frozen AX05 contract shared by the independent conditional and native
construction paths. Definitions and all three fields are unchanged. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The maximal digit contribution, in the parent's zero-based indexing. -/
def maximalDigitTerm (b : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  (NumberTheory.Frontdoor.alphabet b σ n : ℝ) /
    (NumberTheory.Frontdoor.denom b (n + 1) : ℝ)

/-- The actual weight growth and maximal tail estimate needed by AX06. -/
structure AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE : Prop where
  domination : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    ∀ N : ℕ, 1 ≤ N →
      Filter.Tendsto
        (fun j : ℕ =>
          (N : ℝ) ^ (2 * (j + 1)) /
            (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))
        Filter.atTop (nhds (0 : ℝ))
  maximalSummable : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    Summable (maximalDigitTerm b σ)
  tail : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    ∀ j : ℕ,
      (∑' n : ℕ, maximalDigitTerm b σ (n + (j + 1))) ≤
        2 / ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))

end NumberTheory.FrontdoorSpecialisation2
