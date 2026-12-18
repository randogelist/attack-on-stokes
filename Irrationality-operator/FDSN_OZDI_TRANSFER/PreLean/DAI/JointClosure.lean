import FDSN_OZDI_TRANSFER.PreLean.DAI.JointMomentBackend
import FDSN_OZDI_TRANSFER.PreLean.DAI.JointPrimeDetector
import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
Single-CX closure using direct prime-predecessor detection.
The generic prime-row interface remains an optional independent theorem,
not a dependency of this capstone. The canonical arithmetic moment
instance is fixed explicitly; no external spectral identification is asserted.
-/
noncomputable section
namespace FDSNOZDITransfer.PreLean.DAI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open CX01OZDI

def CX_PNT_DAI : Prop := PNT_DAI canonicalPrincipalMomentData

/-- Direct closure for every existing admissible arithmetic moment record. -/
theorem ozdi_of_PNT_DAI_direct
    (D : PrincipalAHVRMomentData) (hPNT : PNT_DAI D) :
    _root_.OZDI.Statement := by
  classical
  by_contra hOZDI
  obtain ⟨P, hminimal, hRelation, hGradient⟩ :=
    FDSNOZDITransfer.PreLean.minimalRelationBridge_derived hOZDI
  obtain ⟨i, hi⟩ := hGradient
  obtain ⟨p, hp⟩ := separation_at_prime P ⟨i, hi⟩
  exact hp (coefficient_zero_at_prime_of_PNT_DAI
    D (jointMomentReconstruction D) jointCoeffSummable hPNT P hRelation p)

theorem PNT_DAI_OZDI_JOINT_CLOSURE
    (hCX : CX_PNT_DAI) : _root_.OZDI.Statement :=
  ozdi_of_PNT_DAI_direct canonicalPrincipalMomentData hCX

#check ozdi_of_PNT_DAI_direct
#check PNT_DAI_OZDI_JOINT_CLOSURE
#print axioms ozdi_of_PNT_DAI_direct
#print axioms PNT_DAI_OZDI_JOINT_CLOSURE

end FDSNOZDITransfer.PreLean.DAI
