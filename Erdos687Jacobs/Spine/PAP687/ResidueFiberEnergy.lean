import Spine.PAP687.CollisionParseval

/-!
PAP-687 prelean: residue-fiber energy receiver.

The fiber-partition identity is explicit certificate data. This
keeps the collision multiplicities visible and prevents replacing
the collision Gram by a diagonal sum without proof.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {I : Type*} (q : ℕ)
variable (S : Finset I) (e : I → ZMod q) (u : I → ℂ)

/-- Coefficient aggregated over the fiber of residue r. -/
def residueFiberCoefficient (r : ZMod q) : ℂ :=
  ∑ i ∈ S.filter (fun i => e i = r), u i

/-- Collision energy directly on the original index set. -/
def collisionFiberEnergy : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S,
    if e i = e j then (star (u i) * u j).re else 0

/-- Exact partition certificate converting collision pairs into
squared norms of residue-fiber coefficients. -/
structure ResidueFiberEnergyCertificate where
  identity :
    collisionFiberEnergy q S e u =
      ∑ r ∈ S.image e, ‖residueFiberCoefficient q S e u r‖ ^ 2

/-- The certified fiber representation is nonnegative. -/
theorem collisionFiberEnergy_nonneg
    (C : ResidueFiberEnergyCertificate q S e u) :
    0 ≤ collisionFiberEnergy q S e u := by
  rw [C.identity]
  exact Finset.sum_nonneg fun r hr => sq_nonneg _

end Erdos687Jacobs.Spine.PAP687
