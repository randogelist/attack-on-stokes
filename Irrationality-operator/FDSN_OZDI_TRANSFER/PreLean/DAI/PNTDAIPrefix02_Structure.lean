import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIPrefix01_Base
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-! Prefix 02: minimal-relation and structural OZDI receiver. -/

open FDSNOZDITransfer.PreLean
open CX01OZDI

#check minimalRelationBridge_derived
#check ozdi_iff_functionalAnnihilation
#check MinimalRelationBridge
#check FunctionalAnnihilation
#check OZDI.Statement

#print axioms minimalRelationBridge_derived
#print axioms ozdi_iff_functionalAnnihilation
