import LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open SoftATierGrandRHArithmeticClosure
open SoftATierPoissonLelongArithmeticClosure

/-!
# Soft A-Tier Poisson--Lelong arithmetic closure audit

The selected PLSI package contains adapters and local-zero domination, not an
RH-level target. The optional reverse arithmetic coverage is audited separately
because it is needed only for the replacement equivalence

`GlobalConservation <-> FiniteArithmeticBound`.
-/

/-- The selected PLSI package is a visible custom dependency. -/
example : PLSIArithmeticBridgePackage :=
  plsiArithmeticBridgePackage

/-- Both global and local PLSI identities are available from the adapters. -/
example :
    (∀ D, PoissonLelong.PLSI (globalAdapter.data D)) ∧
      (∀ v : Place, PoissonLelong.PLSI (localAdapter v).data) :=
  ⟨SOFT_A_TIER_GLOBAL_PLSI_IDENTITIES,
    SOFT_A_TIER_LOCAL_PLSI_IDENTITIES⟩

/-- The project endpoint assembly yields global spectral conservation. -/
example : GlobalConservation globalAdapter :=
  SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION

/-- The explicit local comparison yields the selected finite-place Ramanujan node. -/
example : RAMANUJAN_GL satakeFamily :=
  SOFT_A_TIER_RAMANUJAN_GL

/-- Local spectral conservation is derived from Ramanujan and the local adapters. -/
example : LocalConservation localAdapter :=
  SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION

/-- Global and local conservation hold simultaneously. -/
example : GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION

/-- Forward PLSI conservation reaches the finite arithmetic criterion without
using the reverse extension. -/
example :
    GlobalConservation globalAdapter →
      FiniteArithmeticBound arithmeticData :=
  GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND

/-- A supplied reverse coverage closes the exact PLSI/arithmetic equivalence. -/
example (E : EquivalenceExtension) :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND E

/-- The selected replacement-equivalence atlas keeps its reverse dependency visible. -/
example :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND

/-- Under reverse coverage, finite arithmetic control also reaches Ramanujan. -/
example (E : EquivalenceExtension) :
    FiniteArithmeticBound arithmeticData →
      RAMANUJAN_GL satakeFamily :=
  FINITE_ARITHMETIC_BOUND_TO_RAMANUJAN_GL E

/-- The complete proof-carrying selected consequence object. -/
example : FormalProperties :=
  formalProperties

/-- Proposition-level capstone. -/
example :
    GlobalConservation globalAdapter ∧
    FiniteArithmeticBound arithmeticData ∧
    RAMANUJAN_GL satakeFamily ∧
    LocalConservation localAdapter ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_CLOSURE

/- Keep generic theorem composition and selected custom dependencies distinct. -/
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.grandRHPlus_of_arithmeticGrandRH
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.plsiArithmeticBridgePackage
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_GLOBAL_PLSI_IDENTITIES
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_LOCAL_PLSI_IDENTITIES
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.equivalenceExtension
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.FINITE_ARITHMETIC_BOUND_TO_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierPoissonLelongArithmeticClosure.SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_CLOSURE

end LanglandsAssembly
