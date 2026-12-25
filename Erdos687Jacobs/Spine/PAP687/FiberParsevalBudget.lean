import Spine.PAP687.CollisionParsevalReal
import Spine.PAP687.ResidueFiberEnergy

/-!
PAP-687 prelean: transfer collision-aware character Parseval
to residue-fiber energy and its explicit budget.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Character packet energy expressed through the collision Gram. -/
def collisionPacketEnergy
    {I : Type*} (q : ℕ) (S : Finset I)
    (e : I → ZMod q) (u : I → ℂ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q,
    ‖collisionPacket q S e u χ‖ ^ 2

/-- Exact character energy equals totient times collision-fiber
energy. -/
theorem collisionPacketEnergy_eq
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i)) :
    collisionPacketEnergy q S e u =
      (q.totient : ℝ) *
        ∑ i ∈ S, ∑ j ∈ S,
          if e i = e j then (star (u i) * u j).re else 0 :=
  collisionPacket_parseval_real q S e u hunit

/-- A fiber-energy certificate gives nonnegative character energy. -/
theorem collisionPacketEnergy_nonneg
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hfiber : 0 ≤
      ∑ i ∈ S, ∑ j ∈ S,
        if e i = e j then (star (u i) * u j).re else 0) :
    0 ≤ collisionPacketEnergy q S e u := by
  rw [collisionPacketEnergy_eq q S e u hunit]
  exact mul_nonneg (Nat.cast_nonneg _) hfiber

end Erdos687Jacobs.Spine.PAP687
