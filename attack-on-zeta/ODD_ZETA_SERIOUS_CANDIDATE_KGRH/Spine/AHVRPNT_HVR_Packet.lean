import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNTAttachment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/--
KGRH-specific HVR packet. Its first index is the AHVRPNT moment depth;
the second index is the internal HVR packet-cell coordinate.
-/
abbrev KGRHHVRPacket := ℕ → ℕ → ℂ

/-- Finite HVR row variation at moment depth n. -/
def kgrhHVRPacketVariation
    (F : KGRHHVRPacket) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ‖F n j‖

/-- Existing HVR epsilon-exponential packet growth convention. -/
def KGRHHVRPacketSubexponential (F : KGRHHVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        kgrhHVRPacketVariation F n ≤ C * Real.exp (ε * (n : ℝ))

/-- The equivalent base-b subexponential bound for a coefficient sequence. -/
def KGRHCoefficientSubexponential (a : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * b ^ n

/--
The exact cross-family bridge obligation.

The HVR packet cell (n,0) must be identified with the actual AHVRPNT
coefficient for the same k,L,n. This is stronger and more auditable than
postulating an unrelated norm bound. The existing automorphic packet
theorem uses precisely this kind of one-cell identification, but its
old cell identity is not automatically this KGRH identity.
-/
structure AHVRPNTKGRHHVRBridgeSlice (k L : ℕ) where
  ahvrpnt : AHVRPNTKGRHAttachmentSlice k L
  packet : KGRHHVRPacket
  packetSubexponential : KGRHHVRPacketSubexponential packet
  cellIdentification : ∀ n : ℕ,
    packet n 0 = ahvrpnt.moment n

/-- A single identified packet cell is bounded by the full row variation. -/
theorem AHVRPNTKGRHHVRBridgeSlice.momentNorm_le_packetVariation
    {k L : ℕ} (B : AHVRPNTKGRHHVRBridgeSlice k L) (n : ℕ) :
    ‖B.ahvrpnt.moment n‖ ≤ kgrhHVRPacketVariation B.packet n := by
  rw [← B.cellIdentification n]
  unfold kgrhHVRPacketVariation
  have hmem : 0 ∈ Finset.range (n + 1) := by simp
  exact Finset.single_le_sum
    (fun j _ => norm_nonneg (B.packet n j)) hmem

/--
HVR packet subexponentiality transfers to the AHVRPNT coefficients,
for the exact same k,L. No positivity-to-cancellation inference is used:
the transfer is solely the one-cell norm domination.
-/
theorem AHVRPNTKGRHHVRBridgeSlice.coefficientSubexponential
    {k L : ℕ} (B : AHVRPNTKGRHHVRBridgeSlice k L) :
    KGRHCoefficientSubexponential B.ahvrpnt.moment := by
  intro b hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  obtain ⟨C, hC, hpacket⟩ :=
    B.packetSubexponential (Real.log b) hlog
  refine ⟨C, hC, ?_⟩
  intro n
  have hexp : Real.exp (Real.log b * (n : ℝ)) = b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ih,
          Real.exp_log (lt_trans zero_lt_one hb), pow_succ]
  calc
    ‖B.ahvrpnt.moment n‖ ≤ kgrhHVRPacketVariation B.packet n :=
      B.momentNorm_le_packetVariation n
    _ ≤ C * Real.exp (Real.log b * (n : ℝ)) := hpacket n
    _ = C * b ^ n := by rw [hexp]

/-- Universal HVR attachment; both arithmetic parameters remain universal. -/
def AHVRPNTKGRHHVRBridgeAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (AHVRPNTKGRHHVRBridgeSlice k L)

/-- Universal packet control gives universal coefficient subexponentiality. -/
theorem AHVRPNTKGRHHVRBridgeAll.coefficientSubexponential
    (h : AHVRPNTKGRHHVRBridgeAll) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      KGRHCoefficientSubexponential
        (Classical.choice (h k hk L hL)).ahvrpnt.moment := by
  intro k hk L hL
  let B : AHVRPNTKGRHHVRBridgeSlice k L := Classical.choice (h k hk L hL)
  exact B.coefficientSubexponential

/--
The remaining analytic conversion is deliberately isolated:
coefficient subexponentiality must be converted into full-disk
analyticity of the AHVRPNT germ. This field is NOT supplied by the
HVR packet interface above and must be proved from the power-series
radius theorem before the attachment can close KGRH.
-/
structure AHVRPNTFullDiskClosure (k L : ℕ) where
  bridge : AHVRPNTKGRHHVRBridgeSlice k L
  coefficientToFullDisk :
    KGRHCoefficientSubexponential bridge.ahvrpnt.moment →
      ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ bridge.ahvrpnt.C w

/-- Full-disk closure discharges the analytic field in the AHVRPNT
attachment, retaining the original arithmetic and universal parameters. -/
theorem AHVRPNTFullDiskClosure.toActualLogDerivative
    {k L : ℕ} (B : AHVRPNTFullDiskClosure k L) :
    Nonempty (StrongKGRHActualLogDerivativeSlice k L) := by
  let A : AHVRPNTKGRHAttachmentSlice k L := B.bridge.ahvrpnt
  have hcoeff : KGRHCoefficientSubexponential A.moment :=
    B.bridge.coefficientSubexponential
  have hC : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ A.C w :=
    B.coefficientToFullDisk hcoeff
  let A' : AHVRPNTKGRHAttachmentSlice k L :=
    { A with C_analytic := hC }
  exact A'.toActualLogDerivative

end AttackOnZetaSeriousCandidateKGRH
