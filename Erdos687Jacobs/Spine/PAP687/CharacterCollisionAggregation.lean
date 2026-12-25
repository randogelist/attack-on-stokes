import Spine.PAP687.NativePacketParseval

/-!
PAP-687 prelean: aggregate colliding residue coefficients before
using the injective-residue Parseval donor.

The aggregation identity is explicit data. This prevents applying
the distinct-residue Parseval formula to a non-injective residue map.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {q : ℕ} [NeZero q]

/-- Aggregate coefficients over all indices representing one
residue class. -/
def residueAggregate
    {I : Type*} (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (r : ZMod q) : ℂ :=
  ∑ i ∈ S.filter (fun i => e i = r), u i

/-- The distinct residue support of a finite packet. -/
def residueSupport
    {I : Type*} (S : Finset I) (e : I → ZMod q) : Finset (ZMod q) :=
  S.image e

/-- Exact collision-aggregation certificate. -/
structure CollisionAggregationCertificate
    {I : Type*} (S : Finset I) (e : I → ZMod q) (u : I → ℂ) where
  packet_eq : ∀ χ : DirichletCharacter ℂ q,
    nativePacket q S e u χ =
      ∑ r ∈ residueSupport S e,
        residueAggregate S e u r * χ r

/-- Once aggregation is supplied, the packet is represented on
distinct residue classes and is eligible for native Parseval. -/
theorem collisionAggregatedPacket
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (C : CollisionAggregationCertificate (q := q) S e u)
    (χ : DirichletCharacter ℂ q) :
    nativePacket q S e u χ =
      ∑ r ∈ residueSupport S e,
        residueAggregate S e u r * χ r :=
  C.packet_eq χ

end Erdos687Jacobs.Spine.PAP687
