import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Contract_uncompiled

/-! Two smaller explicit proof obligations for the AX05 conditional subspine.
These are named propositions, not global axioms or established proofs. -/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

/-- AX05.2: eventual lower power comparison for the actual clipped weight. -/
def AX05_SUBAX_INTERIOR_WEIGHT_LOWER : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
    ∀ᶠ n : ℕ in atTop,
      (denom b n : ℝ) ^ exponent σ ≤ (weight b σ n : ℝ)

/-- AX05.3: geometric domination by the concrete cubic denominator power.
This input mentions no weights, no maximal digits, and no AX05 receiver. -/
def AX05_SUBAX_DENOM_GEOMETRIC_BOUND : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
    ∀ N : ℕ, 1 ≤ N →
      ∀ᶠ n : ℕ in atTop,
        (N : ℝ) ^ (2 * n) / (denom b n : ℝ) ^ exponent σ ≤
          (1 / 2 : ℝ) ^ n

end NumberTheory.FrontdoorSpecialisation2
