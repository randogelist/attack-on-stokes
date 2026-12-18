import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
Native audit root for the minimal conditional PNT-DAI => OZDI closure.
This target intentionally excludes the experimental AHVRMomentInterchange
and MomentPrimeRecovery modules. It audits only the exact conditional
receiver and its explicit hypotheses.
-/

open FDSNOZDITransfer.PreLean.DAI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSNOZDIPrimeLift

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
