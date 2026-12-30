import Mo152672.Spine.S03_PartialIterFold

/-!
# S04 — global weak localization contract

The cutoff support is contained in Ω. Therefore, to regularize χu on all
of Euclidean space, the localized weak derivative identity must hold for
every compactly supported smooth test function on Euclidean space, without
requiring the test support itself to lie in Ω. The original weak identity
is applied to χφ, whose support is contained in Ω.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}
abbrev E'' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Product multi-index binomial coefficient. -/
def multiBinom (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, (Nat.choose (α i) (β i) : ℝ)

/-- Formal localized derivative family in the fixed partialIter convention. -/
noncomputable def localizedDerivative
    (χ : E'' d → ℝ)
    (D : (Fin d → ℕ) → E'' d → ℝ)
    (α : Fin d → ℕ) : E'' d → ℝ :=
  fun x =>
    ∑ β ∈ Finset.Iic α,
      multiBinom α β *
        partialIter (α - β) χ x * D β x

/-- The required global weak derivative identity for χu. -/
def GlobalWeakLocalizationGoal
    (Ω : Set (E'' d)) (χ u : E'' d → ℝ)
    (D : (Fin d → ℕ) → E'' d → ℝ) (α : Fin d → ℕ) : Prop :=
  tsupport χ ⊆ Ω ∧
  ∀ φ : E'' d → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, localizedDerivative χ D α x * φ x =
        (-1 : ℝ) ^ (∑ i : Fin d, α i) *
          ∫ x, (χ x * u x) * partialIter α φ x

end OMA.S_mo_152672.Spine
