import Spine.PAP687.CharacterCollisionAggregation
import Spine.PAP687.NativePacketParseval

/-!
PAP-687 prelean: after exact fiber aggregation, apply the
distinct-residue native Parseval theorem to the quotient packet.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {q : ℕ} [NeZero q]

/-- The aggregated packet has distinct residue labels by construction,
so native Parseval applies once every supported residue is a unit. -/
theorem collisionAggregated_parseval
    {I : Type*} (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (C : CollisionAggregationCertificate (q := q) S e u)
    (hunit : ∀ r ∈ residueSupport S e, IsUnit r) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖nativePacket q (residueSupport S e)
        (fun r : ZMod q => r)
        (residueAggregate S e u) χ‖ ^ 2) =
      (q.totient : ℝ) *
        ∑ r ∈ residueSupport S e,
          ‖residueAggregate S e u r‖ ^ 2 := by
  apply nativePacket_parseval
  · exact hunit
  · intro r hr s hs hrs
    exact hrs

/-- The original colliding packet equals its fiber-aggregated
distinct-residue packet, character by character. -/
theorem collisionAggregatedPacket_eq
    {I : Type*} (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (C : CollisionAggregationCertificate (q := q) S e u)
    (χ : DirichletCharacter ℂ q) :
    nativePacket q S e u χ =
      nativePacket q (residueSupport S e)
        (fun r : ZMod q => r) (residueAggregate S e u) χ := by
  rw [C.packet_eq χ]
  rfl

end Erdos687Jacobs.Spine.PAP687
