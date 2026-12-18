import FDSN_OZDI_TRANSFER.PreLean.DAI.JointClosure
import FDSN_OZDI_TRANSFER.PreLean.DAI.JointConverseCore
import FDSN_OZDI_TRANSFER.PreLean.DAI.JointProjections

/-!
Post-closure projections. This module is deliberately downstream of
both arithmetic gates; its source is not evidence that they passed.
-/
noncomputable section
namespace FDSNOZDITransfer.PreLean.DAI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

theorem CX_PNT_DAI_iff_OZDI : CX_PNT_DAI ↔ _root_.OZDI.Statement :=
  ⟨PNT_DAI_OZDI_JOINT_CLOSURE, PNT_DAI_of_OZDI canonicalPrincipalMomentData⟩

theorem CX_PNT_DAI_odd_values_independent (h : CX_PNT_DAI) :
    AlgebraicIndependent ℚ (fun k : ℕ => riemannZeta (2 * (k : ℂ) + 3)) :=
  ozdi_odd_values_independent (PNT_DAI_OZDI_JOINT_CLOSURE h)

theorem CX_PNT_DAI_odd_value_transcendental (h : CX_PNT_DAI) (k : ℕ) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 3)) :=
  ozdi_odd_value_transcendental (PNT_DAI_OZDI_JOINT_CLOSURE h) k

#print axioms CX_PNT_DAI_iff_OZDI
#print axioms CX_PNT_DAI_odd_values_independent
#print axioms CX_PNT_DAI_odd_value_transcendental

end FDSNOZDITransfer.PreLean.DAI
