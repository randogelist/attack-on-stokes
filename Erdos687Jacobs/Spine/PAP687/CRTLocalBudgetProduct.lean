import Spine.PAP687.CollisionTensorBudget

/-!
PAP-687 prelean: product of local CRT energy budgets.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Local factors are bounded by supplied coordinate budgets. -/
structure LocalFactorBound (P : Type*) [Fintype P] where
  factor : P → ℝ
  budget : P → ℝ
  factor_nonneg : ∀ p, 0 ≤ factor p
  budget_nonneg : ∀ p, 0 ≤ budget p
  factor_le : ∀ p, factor p ≤ budget p

/-- Product of local factors is bounded by the product budget. -/
theorem localFactor_product_le
    {P : Type*} [Fintype P] (L : LocalFactorBound P) :
    (∏ p : P, L.factor p) ≤ ∏ p : P, L.budget p := by
  apply Finset.prod_le_prod
  · intro p hp
    exact L.factor_nonneg p
  · intro p hp
    exact L.factor_le p

end Erdos687Jacobs.Spine.PAP687
