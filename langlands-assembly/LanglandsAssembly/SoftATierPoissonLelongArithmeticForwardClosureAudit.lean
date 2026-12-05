import LanglandsAssembly.SoftATierPoissonLelongArithmeticForwardClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open SoftATierGrandRHArithmeticClosure
open SoftATierPoissonLelongArithmeticClosure
open SoftATierPoissonLelongArithmeticForwardClosure

/-!
# Forward-only Soft A-Tier PLSI arithmetic audit

The selected capstone must expose the project endpoint assembly, arithmetic
bridge package, and PLSI/local bridge package. It must not depend on the
optional reverse-equivalence extension.
-/

/-- The selected forward proof-carrying object. -/
example : ForwardFormalProperties :=
  forwardFormalProperties

/-- Exact forward-only capstone. -/
example :
    GlobalConservation globalAdapter ∧
    FiniteArithmeticBound arithmeticData ∧
    RAMANUJAN_GL satakeFamily ∧
    LocalConservation localAdapter ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_FORWARD_CLOSURE

/-- The reverse extension remains confined to the separate equivalence atlas. -/
example :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND

#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticForwardClosure.forwardFormalProperties
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticForwardClosure.SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_FORWARD_CLOSURE
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.equivalenceExtension

end LanglandsAssembly
