import Spine.PAP687.ResidueFiberEnergy
import Spine.PAP687.CRTGramTensor

/-!
PAP-687 prelean: collision-fiber energy under a certified CRT
tensor factorization. The tensor factorization and local energy
bounds remain explicit attachment data.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- A local energy budget for each CRT coordinate. -/
structure LocalGramBudget (P : Type*) [Fintype P] where
  bound : P → ℝ
  nonneg : ∀ p, 0 ≤ bound p

/-- Product of the local Gram budgets. -/
def globalGramBudget
    {P : Type*} [Fintype P] (L : LocalGramBudget P) : ℝ :=
  ∏ p : P, L.bound p

/-- The product budget is nonnegative. -/
theorem globalGramBudget_nonneg
    {P : Type*} [Fintype P] (L : LocalGramBudget P) :
    0 ≤ globalGramBudget L := by
  unfold globalGramBudget
  exact Finset.prod_nonneg fun p hp => L.nonneg p

/-- A tensor-factorized global Gram certificate carries the
coordinatewise product budget as explicit analytic data. -/
structure CollisionTensorBudgetCertificate
    (P : Type*) [Fintype P] (α : Type*)
    (W : α → α → ℂ) where
  localBudget : LocalGramBudget P
  globalBound : ℝ
  globalBound_nonneg : 0 ≤ globalBound
  product_le : globalGramBudget localBudget ≤ globalBound
  kernel_nonnegative : ∀ x, 0 ≤ (W x x).re

end Erdos687Jacobs.Spine.PAP687
