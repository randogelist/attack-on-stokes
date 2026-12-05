import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open NativeTRCMForwardClosure

/-- The historical Cayley structural interface is now inhabited natively. -/
example : ATierGrandRHStructural.IdentityPackage :=
  nativeCayleyIdentityPackage

/-- The published TR/CM family is re-encoded without changing its zero predicate. -/
example : LanglandsFamily :=
  publishedTRCMAsLanglandsFamily

/-- The positive reduction is the native identity reduction on the same zeros. -/
example :
    PositiveDedekindCayleyReduction
      nativeCayleyIdentityPackage
      publishedTRCMDedekindFamily
      publishedTRCMAsLanglandsFamily :=
  publishedTRCMIdentityPositiveReduction

/-- Published TR/CM Dedekind RH closes GrandRH-plus for the same re-encoded family. -/
example : GRAND_RH_PLUS publishedTRCMAsLanglandsFamily :=
  LITERATURE_CONDITIONAL_NATIVE_TRCM_GRAND_RH_PLUS

/-- The full structural consequence package remains available. -/
example :
    SoftATierGrandRHClosure.FormalProperties
      nativeCayleyIdentityPackage
      publishedTRCMAsLanglandsFamily :=
  LITERATURE_CONDITIONAL_NATIVE_TRCM_FORMAL_PROPERTIES

/-
Expected boundary:

* all native Cayley definitions, identities, family re-encoding, and the
  identity positive reduction use only standard Lean foundations;
* the two final literature-conditional theorems expose only
  `PublishedTRCMDedekindAdapter.publishedEndpointPackage` as a custom axiom;
* `ATierGrandRHStructural.cayleyAxiomEndpointPackage`,
  `ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint`,
  `ATierableProjectEndpointAssembly.projectEndpointAssembly`,
  `potentiallyATierableConditions`, and `selectedFamilyToPublishedTRCM` are
  absent.
-/
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.NativeCayley.dyadicScale_eq_one_iff
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.NativeCayley.cayleyDefect_eq_zero_iff
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.NativeCayley.cayleyContraction_eq_one_iff
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.NativeCayley.cayleyStep_unit_saturates_iff_center
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.NativeCayley.offLineCapturedBySlope
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.nativeCayleyIdentityPackage
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.dedekindAsLanglandsFamily
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.identityPositiveReduction
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.publishedTRCMIdentityPositiveReduction
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.LITERATURE_CONDITIONAL_NATIVE_TRCM_GRAND_RH_PLUS
#print axioms LanglandsAssembly.NativeTRCMForwardClosure.LITERATURE_CONDITIONAL_NATIVE_TRCM_FORMAL_PROPERTIES

end LanglandsAssembly
