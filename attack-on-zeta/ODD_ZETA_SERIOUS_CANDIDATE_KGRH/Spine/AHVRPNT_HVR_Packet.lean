import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNTAttachment

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
KGRH-specific HVR packet, using the same packet-variation convention
as the existing LanglandsAssembly HVR packet interface.

The packet is indexed by the full arithmetic pair (k,L). No fixed
weight, fixed modulus, or cofinal-modulus restriction is built in.
-/
abbrev KGRHHVRPacket := ℕ → ℕ → ℂ

/-- Finite packet variation at moment depth d. -/
def kgrhHVRPacketVariation
    (F : KGRHHVRPacket) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ‖F d j‖

/-- Subexponential HVR packet growth. -/
def KGRHHVRPacketSubexponential (F : KGRHHVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ,
        kgrhHVRPacketVariation F d ≤ C * Real.exp (ε * (d : ℝ))

/--
HVR readout contract for the AHVRPNT coefficient sequence.

momentBound is the substantive operator/readout estimate: each
AHVRPNT coefficient is dominated by the corresponding finite HVR
packet variation. momentIdentification identifies the readout with
the actual coefficient sequence of the AHVRPNT germ.

Neither field is inferred from positivity or from the master isometry.
They are explicit proof obligations.
-/
structure KGRHHVRMomentReadout (k L : ℕ) where
  packet : KGRHHVRPacket
  momentReadout : ℕ → ℂ
  packetSubexponential : KGRHHVRPacketSubexponential packet
  momentBound : ∀ n : ℕ,
    ‖momentReadout n‖ ≤ kgrhHVRPacketVariation packet n

/--
Attach the HVR readout to the exact AHVRPNT germ coefficients for
the same universal parameters (k,L).
-/
structure AHVRPNTKGRHHVRBridgeSlice (k L : ℕ) where
  ahvrpnt : AHVRPNTKGRHAttachmentSlice k L
  hvr : KGRHHVRMomentReadout k L
  momentIdentification : ∀ n : ℕ,
    ahvrpnt.moment n = hvr.momentReadout n

/--
The HVR subexponential packet estimate transfers to subexponential
growth of the actual AHVRPNT coefficients.

This is the elementary norm/readout leg of the bridge; it does not
prove that the packet exists or that its variation is subexponential.
-/
theorem AHVRPNTKGRHHVRBridgeSlice.momentSubexponential
    {k L : ℕ} (B : AHVRPNTKGRHHVRBridgeSlice k L) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ,
          ‖B.ahvrpnt.moment n‖ ≤ C * Real.exp (ε * (n : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := B.hvr.packetSubexponential ε hε
  refine ⟨C, hC, ?_⟩
  intro n
  rw [B.momentIdentification n]
  exact (B.hvr.momentBound n).trans (hbound n)

/-- Universal HVR attachment, retaining all odd-zeta weights and moduli. -/
def AHVRPNTKGRHHVRBridgeAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (AHVRPNTKGRHHVRBridgeSlice k L)

/--
Universal packet/readout control supplies the universal
subexponential AHVRPNT coefficient estimate.
-/
theorem AHVRPNTKGRHHVRBridgeAll.momentSubexponential
    (h : AHVRPNTKGRHHVRBridgeAll) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
        ∀ (ε : ℝ), 0 < ε →
          ∃ C : ℝ, 0 < C ∧
            ∀ n : ℕ,
              ‖(Classical.choice (h k hk L hL)).ahvrpnt.moment n‖
                ≤ C * Real.exp (ε * (n : ℝ)) := by
  intro k hk L hL ε hε
  let B : AHVRPNTKGRHHVRBridgeSlice k L := Classical.choice (h k hk L hL)
  exact B.momentSubexponential ε hε

end AttackOnZetaSeriousCandidateKGRH
