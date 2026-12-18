import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIPrefix03_PrimeLift
import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-! Prefix 04: complete conditional PNT-DAI => OZDI receiver. -/

open FDSNOZDITransfer.PreLean.DAI

#check PNT_DAI
#check PNT_DAI_RELATION_MOMENT_ADMISSION
#check dirichletCoeff_zero_of_PNT_DAI
#check coefficient_zero_at_prime_of_PNT_DAI
#check ozdi_of_PNT_DAI
#check PNT_DAI_OZDI_CONDITIONAL_CLOSURE
#check pnt_dai_ozdi_conditional_closure

#print axioms dirichletCoeff_zero_of_PNT_DAI
#print axioms coefficient_zero_at_prime_of_PNT_DAI
#print axioms ozdi_of_PNT_DAI
#print axioms pnt_dai_ozdi_conditional_closure
