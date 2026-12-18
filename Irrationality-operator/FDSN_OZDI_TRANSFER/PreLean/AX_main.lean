import FDSN_OZDI_TRANSFER.PreLean.main
import FDSN_OZDI_TRANSFER.PreLean.Spine.SelectedAXInputs

/-!
# Opt-in AX-augmented PreLean root for OZDI

This root does not alter the default PreLean target.

It collects:
* finite-slope QQRH theorem instances A39-A42 and A46 from the pinned
  RemoteQQRH source packet;
* the von-Mangoldt divisor identity A16 from Mathlib;
* the separate explicit classical-RH CX input;
* cofinal QQRH derived from RH through
  RHMaster.rh_iff_cofinalSlopeQQRH;
* the existing OZDI <-> P-functional-annihilation structural receiver.

Cofinal QQRH is not a second independent CX. The finite slope entries
are theorem donors, not local axioms. FDSP2 and AHVR remain optional
research sources and are not needed by this minimal PFA capstone.

The remaining relation-sensitive transfer is RH/cofinal-QQRH -> PFA.
No PFA or OZDI statement is assumed.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.AXAugmented

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX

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

#check selected_inputs_available
#check classicalRH_iff_cofinalQQRH
#check cofinalQQRHSlope
#check cofinalQQRHSlope_spec
#check ozdi_of_selected_RH_and_RHToPFA

#print axioms selected_inputs_available
#print axioms cofinalQQRHSlope_spec
#print axioms ozdi_of_selected_RH_and_RHToPFA

end FDSNOZDITransfer.PreLean.AXAugmented
