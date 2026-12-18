import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
Native-worker declaration and axiom audit for the PNT-DAI conditional
OZDI closure. This file is an audit root, not a proof of the upstream
PNT-DAI relation-moment transfer.
-/

open FDSNOZDITransfer.PreLean.DAI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSN_OZDI_PRIME_LIFT

#check PNT_DAI_RELATION_MOMENT_ADMISSION
#check PNT_DAI_TRANSFER
#check canonicalPrincipalMomentReconstruction
#check ozdi_of_PNT_DAI_transfer
#check ozdi_of_CX_PNT_DAI
#check PNT_DAI_OZDI_CONDITIONAL_CLOSURE
#check pnt_dai_ozdi_conditional_closure

#print axioms canonicalPrincipalMomentReconstruction
#print axioms ozdi_of_PNT_DAI_transfer
#print axioms ozdi_of_CX_PNT_DAI
#print axioms pnt_dai_ozdi_conditional_closure
