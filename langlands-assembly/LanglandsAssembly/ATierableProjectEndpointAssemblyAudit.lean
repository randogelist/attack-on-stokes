import LanglandsAssembly.ATierableProjectEndpointAssembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierableProjectEndpointAssembly

/-- The complete project input package is available through one visible axiom. -/
example : Nonempty ProjectEndpointAssembly :=
  A_TIERABLE_PROJECT_ENDPOINT_ASSEMBLY

/-- The previously constructed project endpoint interfaces remain callable. -/
example : NativeEndpointBatch :=
  A_TIERABLE_PROJECT_NATIVE_ENDPOINTS

example : ATierableAxiomEndpoints.HXYEndpointPackage :=
  A_TIERABLE_PROJECT_HXY_ENDPOINT

example : ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  A_TIERABLE_PROJECT_CAYLEY_CLOSURE_ENDPOINT

example : ATierableDirichletGRHIdentities.IdentityPackage :=
  A_TIERABLE_PROJECT_DIRICHLET_GRH_ENDPOINT

/-- The published TR/CM endpoint union supplies the exact Dedekind input. -/
example : DEDEKIND_RH publishedTRCMDedekindFamily :=
  A_TIERABLE_PROJECT_TRCM_DEDEKIND_RH

/-- The target is derived from the endpoint assembly, not stored as a field. -/
example : GRAND_RH_PLUS projectLanglandsFamily :=
  A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- All registered family-level investigation properties are derivable together. -/
example :
    GRAND_RH_PLUS projectLanglandsFamily ∧
    FamilyAllSlopeQQRH projectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH projectLanglandsFamily ∧
    FamilyCayleyZeroLoss cayleyIdentities projectLanglandsFamily ∧
    FamilyCayleySaturation cayleyIdentities projectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities projectLanglandsFamily :=
  A_TIERABLE_PROJECT_FORMAL_PROPERTY_CLOSURE

/-
The generic transport and packaging theorems should remain axiom-clean.  The
selected capstones should expose one project-specific dependency only:
`projectEndpointAssembly`.
-/
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.trcmFamily_dedekindRH
#print axioms LanglandsAssembly.DEDEKIND_RH_TO_GRAND_RH_PLUS
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus
#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.projectEndpointAssembly
#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_ENDPOINT_ASSEMBLY
#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_TRCM_DEDEKIND_RH
#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS
#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_FORMAL_PROPERTY_CLOSURE

end LanglandsAssembly
