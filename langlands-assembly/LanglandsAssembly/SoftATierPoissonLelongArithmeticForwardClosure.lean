import LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierPoissonLelongArithmeticForwardClosure

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open SoftATierGrandRHArithmeticClosure
open SoftATierPoissonLelongArithmeticClosure

/-!
# Forward-only Soft A-Tier PLSI arithmetic capstone

This module separates the selected forward closure from the optional reverse
coverage used by the replacement equivalence atlas.

No theorem here references
`SoftATierPoissonLelongArithmeticClosure.equivalenceExtension`.
The resulting axiom audit should expose the project endpoint assembly, the
arithmetic bridge package, and the PLSI/local bridge package, but not the
reverse arithmetic-to-family coverage.
-/

/-- Proof-carrying forward consequence bundle with no reverse-equivalence field. -/
structure ForwardFormalProperties where
  projectGrandRHPlus :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily
  arithmeticGrandRH : GRAND_RH arithmeticData
  finiteArithmeticBound : FiniteArithmeticBound arithmeticData
  globalPLSI : ∀ D, PoissonLelong.PLSI (globalAdapter.data D)
  localPLSI : ∀ v : Place, PoissonLelong.PLSI (localAdapter v).data
  globalConservation : GlobalConservation globalAdapter
  ramanujan : RAMANUJAN_GL satakeFamily
  localConservation : LocalConservation localAdapter
  globalLocalConservation :
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter

/-- Selected forward-only proof-carrying object. -/
def forwardFormalProperties : ForwardFormalProperties where
  projectGrandRHPlus :=
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS
  arithmeticGrandRH := SOFT_A_TIER_ARITHMETIC_GRAND_RH
  finiteArithmeticBound := SOFT_A_TIER_FINITE_ARITHMETIC_BOUND
  globalPLSI := SOFT_A_TIER_GLOBAL_PLSI_IDENTITIES
  localPLSI := SOFT_A_TIER_LOCAL_PLSI_IDENTITIES
  globalConservation := SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION
  ramanujan := SOFT_A_TIER_RAMANUJAN_GL
  localConservation := SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION
  globalLocalConservation := SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION

/--
Forward-only proposition-level capstone. The proof uses the individual forward
nodes directly so the optional reverse extension cannot enter transitively
through a larger structure.
-/
theorem SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_FORWARD_CLOSURE :
    GlobalConservation globalAdapter ∧
    FiniteArithmeticBound arithmeticData ∧
    RAMANUJAN_GL satakeFamily ∧
    LocalConservation localAdapter ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  ⟨SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION,
    SOFT_A_TIER_FINITE_ARITHMETIC_BOUND,
    SOFT_A_TIER_RAMANUJAN_GL,
    SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION,
    SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION⟩

end SoftATierPoissonLelongArithmeticForwardClosure
end LanglandsAssembly
