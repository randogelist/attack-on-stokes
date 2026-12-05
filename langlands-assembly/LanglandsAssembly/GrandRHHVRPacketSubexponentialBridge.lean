import LanglandsAssembly.GrandRHNativePrimeMomentReceiving

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHHVRPacketSubexponentialBridge

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHNativePrimeMomentReceiving
open GrandRHPrimeTail

/-!
# Historical HVR packet-subexponential bridge

This is the structural 4.33 interface used by the historical
Generalized-Dirichlet-L-Function-Hypothesis HVR packet tower:

  Packet := Nat → Nat → Complex
  variation(F,d) := sum_{j=0}^d ||F(d,j)||
  PacketSubexp(F) := variation(F,d) = exp(o(d)).

The only new cross-family content needed here is a readout bound from the
automorphic finite prime-Laguerre coefficient into the packet variation.
Once that bound is supplied, the historical HVR growth notion converts
natively to the existing Grand-RH `Subexponential` criterion.
-/

abbrev HVRPacket := ℕ → ℕ → ℂ

def hvrPacketVariation (F : HVRPacket) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ‖F d j‖

def HVRPacketSubexponential (F : HVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ,
        hvrPacketVariation F d ≤ C * Real.exp (ε * (d : ℝ))

/-- Cross-family readout from a historical HVR packet to the current
finite prime-Laguerre sequence.  No RH or Grand-RH conclusion is stored. -/
structure AutomorphicHVRPacketReadout (A : AutomorphicData) where
  packet : A.Datum → HVRPacket
  packetSubexp :
    ∀ D : A.Datum, HVRPacketSubexponential (packet D)
  readoutBound :
    ∀ (D : A.Datum) (k : ℕ),
      ‖finitePrimeLaguerre A D k‖ ≤ hvrPacketVariation (packet D) k

/-- Historical epsilon-exponential packet growth converts directly to the
base-b subexponential sequence criterion. -/
theorem subexponential_of_HVRPacketReadout
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketReadout A)
    (D : A.Datum) :
    Subexponential (finitePrimeLaguerre A D) := by
  intro b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  obtain ⟨C, hC, hpacket⟩ :=
    L.packetSubexp D (Real.log b) hlog
  refine ⟨C, hC.le, ?_⟩
  intro k
  have hexp :
      Real.exp (Real.log b * (k : ℝ)) = b ^ k := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hb0]
  calc
    ‖finitePrimeLaguerre A D k‖ ≤
        hvrPacketVariation (L.packet D) k :=
      L.readoutBound D k
    _ ≤ C * Real.exp (Real.log b * (k : ℝ)) :=
      hpacket k
    _ = C * b ^ k := by rw [hexp]

/-- Packet readout therefore closes the native automorphic weighted-L2
frontier. -/
theorem automorphicWeightedL2_of_HVRPacketReadout
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketReadout A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_HVRPacketReadout A L D)

/-- Historical HVR packet growth plus the explicit prime-tail package closes
completed Grand RH on the covered automorphic universe. -/
theorem GRAND_RH_COMPLETED_FROM_HVR_PACKET_READOUT
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (L : AutomorphicHVRPacketReadout A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_HVRPacketReadout A L)

end GrandRHHVRPacketSubexponentialBridge
end LanglandsAssembly
