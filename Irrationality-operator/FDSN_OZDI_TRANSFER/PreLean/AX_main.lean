import FDSN_OZDI_TRANSFER.PreLean.main
import FDSN_OZDI_TRANSFER.PreLean.Spine.SelectedAXInputs
import FDSN_OZDI_TRANSFER.PreLean.Spine.FDSP2Inputs

/-!
# Opt-in AX-augmented PreLean root for OZDI

This root does not alter the default PreLean target.

It collects:
* the selected finite-slope QQRH and von-Mangoldt inputs mirrored from
  the uploaded master AX register;
* the separate explicit classical-RH CX input;
* the FDSP2 A06/A10/A11 theorem donors;
* the existing OZDI <-> P-functional-annihilation structural receiver.

The principal AHVR theorem remains an external donor:
AHVR.principal_character_ahvr at the inspected AHVR-4330 source.
Its package/import boundary must be attached before this root can include
the actual CharacterWitness term. No substitute axiom is introduced here.

Crucially, neither these inputs nor the tensor/Hilbert completion prove
RH -> P-functional annihilation. That edge remains RHToPFA.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.AXAugmented

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.FDSP2Inputs

/-- The selected AX/CX bundle is available as explicit, individually
auditable assumptions. -/
theorem selected_inputs_available : Nonempty Inputs :=
  ⟨selected⟩

/-- Conditional capstone with the remaining relation-sensitive transfer
kept explicit. This does not claim that the AX bundle proves that transfer. -/
theorem ozdi_of_selected_RH_and_RHToPFA
    (hTransfer : RHToPFA) :
    _root_.OZDI.Statement :=
  ozdi_of_rh_transfer hTransfer selected.classicalRH

#check ax06_fdsp2_hypertranscendence
#check ax10_fdsp2_hypertranscendence_germs
#check ax11_ordinary_with_argument
#check selected_inputs_available
#check cofinalQQRHSlope
#check cofinalQQRHSlope_spec
#check ozdi_of_selected_RH_and_RHToPFA

#print axioms selected_inputs_available
#print axioms cofinalQQRHSlope_spec
#print axioms ozdi_of_selected_RH_and_RHToPFA

end FDSNOZDITransfer.PreLean.AXAugmented
