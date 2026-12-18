import FDSN_OZDI_TRANSFER.PreLean.main

/-!
Native admission check for FDSN_OZDI_TRANSFER_PreLean.

This file is intentionally executable only on the authorized native
Leaner worker. It is not evidence until the worker returns a
request-bound FINISHED result and diagnostics.
-/

#check FDSNOZDITransfer.PreLean.minimalRelationBridge_derived
#check FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation
#check FDSNOZDITransfer.PreLean.ClassicalRH
#check FDSNOZDITransfer.PreLean.RHToPFA
#check FDSNOZDITransfer.PreLean.ozdi_of_rh_transfer

#print axioms FDSNOZDITransfer.PreLean.minimalRelationBridge_derived
#print axioms FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation
#print axioms FDSNOZDITransfer.PreLean.ozdi_of_rh_transfer
