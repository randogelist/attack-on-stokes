import Mo152672.Spine.S03_PartialIterFold

/-!
# S04 — weak localization contract

The target identity is stated with the original ordered partialIter.
This file is a contract and notation layer only; the product-rule and
test-function proof is intentionally left for the next implementation
batch. No theorem is asserted from this declaration.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672

variable {d : ℕ}
abbrev E'' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Binomial coefficient for pointwise multi-index comparison. -/
def multiBinom (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, (Nat.choose (α i) (β i) : ℝ)

/-- The localized formal derivative family associated to a cutoff. -/
noncomputable def localizedDerivative
    (χ u : E'' d → ℝ)
    (D : (Fin d → ℕ) → E'' d → ℝ)
    (α : Fin d → ℕ) : E'' d → ℝ :=
  fun x =>
    ∑ β ∈ Finset.Iic α,
      multiBinom α β *
        (partialIter (α - β) χ x) * D β x

/-- Exact weak-localization goal, retaining the original fold convention. -/
def WeakLocalizationGoal
    (Ω : Set (E'' d)) (χ u : E'' d → ℝ)
    (D : (Fin d → ℕ) → E'' d → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ φ : E'' d → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, localizedDerivative χ u D α x * φ x =
        (-1 : ℝ) ^ (∑ i : Fin d, α i) *
          ∫ x, (χ x * u x) * partialIter α φ x

end OMA.S_mo_152672.Spine
