import LanglandsAssembly.GrandRHWeightedL2PrimeMomentReceiving

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHHVRPacketCellReadout

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHAxiomTransport
open GrandRHPrimeTail
open GrandRHWeightedL2PrimeMomentReceiving

/-!
# Historical HVR packet single-cell readout

The historical HVR completed-packet tower uses
`Packet := Nat -> Nat -> Complex` and controls the row variation
`sum_{j=0}^d ||F(d,j)||` subexponentially.

To dominate the current finite prime-Laguerre coefficient, it is enough to
identify that coefficient with a single packet cell, chosen here as j=0.
Nonnegativity of the remaining row norms then gives the required readout bound
automatically.

Thus the new cross-family obligation is reduced from a norm inequality to the
concrete identity

  packet(D,k,0) = finitePrimeLaguerre(A,D,k).
-/

abbrev HVRPacket := ℕ → ℕ → ℂ

def hvrPacketVariation (F : HVRPacket) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ‖F d j‖

def HVRPacketSubexponential (F : HVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ,
        hvrPacketVariation F d ≤ C * Real.exp (ε * (d : ℝ))

/-- The exact one-cell packet identification. -/
structure AutomorphicHVRPacketCellReadout (A : AutomorphicData) where
  packet : A.Datum → HVRPacket
  packetSubexp :
    ∀ D : A.Datum, HVRPacketSubexponential (packet D)
  cell_eq :
    ∀ (D : A.Datum) (k : ℕ),
      packet D k 0 = finitePrimeLaguerre A D k

/-- A single identified packet cell is norm-dominated by the full row
variation. -/
theorem finitePrimeLaguerre_norm_le_packetVariation
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketCellReadout A)
    (D : A.Datum) (k : ℕ) :
    ‖finitePrimeLaguerre A D k‖ ≤
      hvrPacketVariation (L.packet D) k := by
  rw [← L.cell_eq D k]
  unfold hvrPacketVariation
  have hmem : 0 ∈ Finset.range (k + 1) := by simp
  exact Finset.single_le_sum (fun j _ => norm_nonneg (L.packet D k j)) hmem

/-- Historical epsilon-exponential packet growth converts directly to the
current base-b subexponential sequence criterion. -/
theorem subexponential_of_HVRPacketCellReadout
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketCellReadout A)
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
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ih,
        Real.exp_log hb0, pow_succ]
  calc
    ‖finitePrimeLaguerre A D k‖ ≤
        hvrPacketVariation (L.packet D) k :=
      finitePrimeLaguerre_norm_le_packetVariation A L D k
    _ ≤ C * Real.exp (Real.log b * (k : ℝ)) :=
      hpacket k
    _ = C * b ^ k := by rw [hexp]

/-- The single-cell packet identification closes the automorphic weighted-L2
frontier. -/
theorem automorphicWeightedL2_of_HVRPacketCellReadout
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketCellReadout A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_HVRPacketCellReadout A L D)

/-- Historical HVR packet growth plus one exact packet-cell identification and
the explicit prime-tail package closes completed Grand RH. -/
theorem GRAND_RH_COMPLETED_FROM_HVR_PACKET_CELL_READOUT
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (L : AutomorphicHVRPacketCellReadout A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_HVRPacketCellReadout A L)

end GrandRHHVRPacketCellReadout
end LanglandsAssembly

