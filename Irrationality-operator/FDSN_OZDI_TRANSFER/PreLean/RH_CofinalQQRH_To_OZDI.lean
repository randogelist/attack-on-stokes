import FDSN_OZDI_TRANSFER.PreLean.Spine.PrimePowerAdmission

/-!
# (RH and cofinal QQRH) -> OZDI through the P-functional

The previous opaque provider RHAndCofinalQQRHToPFA is replaced by two
separately named mathematical obligations:

* CofinalQQRHPrimePowerControl: the cofinal angular-scale branch yields
  prime-indexed P-gradient coefficient vanishing;
* PrimeToPFunctionalRigidity: prime-indexed vanishing propagates to the
  full P-functional.

The capstone now consumes these explicit intermediate interfaces and the
passed structural PFA -> OZDI receiver. Neither open bridge is postulated
as an axiom or hidden inside a theorem.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.RHCoFinalOZDI

open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.PrimePowerAdmission

/-- The selected RH and cofinal QQRH inputs, together with the two
explicit arithmetic/functional bridges, imply OZDI. -/
theorem ozdi_of_selected_inputs
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeRigidity : PrimeToPFunctionalRigidity) :
    _root_.OZDI.Statement :=
  ozdi_of_selected_prime_power_inputs hPrimeControl hPrimeRigidity

#check ozdi_iff_functionalAnnihilation
#check CofinalQQRHPrimePowerControl
#check PrimeToPFunctionalRigidity
#check ozdi_of_selected_inputs

#print axioms ozdi_of_selected_inputs

end FDSNOZDITransfer.PreLean.RHCoFinalOZDI
