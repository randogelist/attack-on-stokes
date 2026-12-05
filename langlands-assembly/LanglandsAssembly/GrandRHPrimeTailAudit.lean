import LanglandsAssembly.GrandRHPrimeTail

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHAxiomTransport
open GrandRHArithmeticSkeleton
open GrandRHPrimeTail

/-
Focused audit of the prime-Laguerre receiving bridge toward the broader
completed automorphic family.

The generic tail theorem takes all new arithmetic/analytic inputs explicitly.
The final receiving theorem additionally instantiates the historical
HVRBernsteinGrowth endpoint through registeredHVR.
-/

#print axioms LanglandsAssembly.GrandRHPrimeTail.norm_sub_finsetSum_le_majorant
#print axioms LanglandsAssembly.GrandRHPrimeTail.absolutePrimeWeight_nonneg
#print axioms LanglandsAssembly.GrandRHPrimeTail.exponentialTail_of_primeMoment
#print axioms LanglandsAssembly.GrandRHPrimeTail.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_PRIME_MOMENT

end LanglandsAssembly
