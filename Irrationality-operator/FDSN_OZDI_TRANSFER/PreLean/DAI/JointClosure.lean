import FDSN_OZDI_TRANSFER.PreLean.DAI.JointMomentBackend
import FDSN_OZDI_TRANSFER.PreLean.DAI.JointPrimeRows
import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
The single-CX conditional capstone. The canonical arithmetic moment
instance is fixed explicitly. No spectral AHVR identification is asserted.
-/
noncomputable section
namespace FDSNOZDITransfer.PreLean.DAI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

def CX_PNT_DAI : Prop := PNT_DAI canonicalPrincipalMomentData

theorem PNT_DAI_OZDI_JOINT_CLOSURE
    (hCX : CX_PNT_DAI) : _root_.OZDI.Statement :=
  ozdi_of_PNT_DAI canonicalPrincipalMomentData
    (jointMomentReconstruction canonicalPrincipalMomentData)
    jointCoeffSummable primeRowsIndependent_derived hCX

#check PNT_DAI_OZDI_JOINT_CLOSURE
#print axioms PNT_DAI_OZDI_JOINT_CLOSURE

end FDSNOZDITransfer.PreLean.DAI
