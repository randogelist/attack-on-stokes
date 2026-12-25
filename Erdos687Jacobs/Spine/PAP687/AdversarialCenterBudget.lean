import Spine.PAP687.SparseDual
import Spine.PAP687.AdjointGram

/-!
PAP-687 prelean: finite supremum over all adversarial residue
centers and signed selectors.

The finite center/sign spaces make the adversarial maximum
explicit. The arithmetic bound on this maximum remains WX.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S]
variable [DecidableEq B]

/-- All center assignments and unit-sign assignments form a finite
adversarial parameter space. -/
abbrev CenterAssignment := P → B

/-- Finite sign alphabet. -/
abbrev UnitSign := {z : ℂ // z = 1 ∨ z = -1}

/-- Sign assignments taking values in {+1,-1}. -/
def SignAssignment (P : Type*) := P → UnitSign

/-- A real-valued cost for each center/sign choice. -/
def adversarialCost
    (cost : (P → B) → (P → ℂ) → ℝ)
    (b : P → B) (eps : P → ℂ) : ℝ :=
  cost b eps

/-- Uniform finite adversarial budget: every center/sign choice
is bounded by the supplied constant. -/
structure UniformAdversarialBound
    (cost : (P → B) → (P → ℂ) → ℝ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  estimate : ∀ b eps, cost b eps ≤ bound

/-- The uniform estimate applies to the actual selected adversarial
center and signs. -/
theorem adversarialCost_le
    (cost : (P → B) → (P → ℂ) → ℝ)
    (Bnd : UniformAdversarialBound cost)
    (b : P → B) (eps : P → ℂ) :
    cost b eps ≤ Bnd.bound :=
  Bnd.estimate b eps

end Erdos687Jacobs.Spine.PAP687
