import LanglandsAssembly.SoftATierExactPLSIMinimalFrontier

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIMinimalFrontier

/-!
# Exact PLSI minimal reverse-frontier audit

The selected core must be constructible without any reverse frontier.  The
Dedekind, Universal, and Ramanujan reverse interfaces are checked separately.
No selected inhabitant of those three interfaces is introduced by this audit.
-/

/-- The analytic/arithmetic/Cayley core needs only an arbitrary master package. -/
example (M : MasterPackage) : CoreEquivalenceAtlas M :=
  coreEquivalenceAtlas M

/-- The selected exact master exposes the same core without a reverse package. -/
example : Nonempty (CoreEquivalenceAtlas exactMasterBridgePackage) :=
  SOFT_A_TIER_EXACT_PLSI_MINIMAL_FRONTIER_CORE

/-- The Dedekind reverse edge is independent. -/
example (R : DedekindReverseExtension) :
    DEDEKIND_RH exactDedekindFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  dedekindRH_iff_grandRHPlus R

/-- The Universal reverse edge is independent. -/
example (M : MasterPackage) (R : UniversalReverseExtension M) :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  universalRHPlus_iff_grandRHPlus M R

/-- Universal PLSI conservation follows through the same independent edge. -/
example (M : MasterPackage) (R : UniversalReverseExtension M) :
    GlobalConservation M.universalAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  universalConservation_iff_grandRHPlus M R

/-- The Ramanujan reverse edge is independent. -/
example (M : MasterPackage) (R : RamanujanReverseExtension M) :
    GRAND_RH_PLUS exactLanglandsFamily ↔ RAMANUJAN_GL M.satake :=
  grandRHPlus_iff_ramanujan M R

/-- Local PLSI conservation follows through the Ramanujan edge. -/
example (M : MasterPackage) (R : RamanujanReverseExtension M) :
    LocalConservation M.localAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  localConservation_iff_grandRHPlus M R

/-- The three conditions form the complete decomposed replacement atlas. -/
example (M : MasterPackage) (R : FullReverseFrontier M) :
    DecomposedReplacementAtlas M :=
  decomposedReplacementAtlas M R

/-- Every normalized anchor reconstructs the exact proof-carrying master. -/
example (M : MasterPackage) (R : FullReverseFrontier M)
    (h : ReplacementAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfAnchor M R h

/-
Audit goals:

* `coreEquivalenceAtlas` exposes only the master provider package;
* each reverse theorem exposes only its own extension;
* no selected full reverse frontier is assumed;
* the selected core exposes the existing exact master package but no target
  theorem as a fresh axiom;
* the reconstruction theorem remains generic in both the frontier and anchor.
-/
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.coreEquivalenceAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.dedekindRH_iff_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.universalRHPlus_iff_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.universalConservation_iff_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.ramanujanGL_to_grandRHPlus_of_globalZeroDomination
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.grandRHPlus_iff_ramanujan
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.localConservation_iff_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.decomposedReplacementAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.grandRHPlusOfAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.formalPropertiesOfAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.selectedCoreEquivalenceAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIMinimalFrontier.SOFT_A_TIER_EXACT_PLSI_MINIMAL_FRONTIER_CORE
#print axioms LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

end LanglandsAssembly
