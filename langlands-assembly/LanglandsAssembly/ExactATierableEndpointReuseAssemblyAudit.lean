import LanglandsAssembly.ExactATierableEndpointReuseAssembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ExactATierableEndpointReuseAssembly

/-- The repaired registry calls the exact previously registered native batch. -/
example : NativeEndpointBatch :=
  registeredProjectEndpoints.native

example : ATierableAxiomEndpoints.HXYEndpointPackage :=
  registeredProjectEndpoints.hxy

example : ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  registeredProjectEndpoints.cayleyClosure

example : ATierGrandRHStructural.IdentityPackage :=
  registeredProjectEndpoints.cayleyStructural

example : ATierableDirichletGRHIdentities.IdentityPackage :=
  registeredProjectEndpoints.dirichletGRH

example : ATierableAxiomEndpoints.DedekindRHAxiomEndpointPackage :=
  registeredProjectEndpoints.dedekindRH

/-- The published TR/CM endpoint package closes its exact Dedekind union. -/
example : DEDEKIND_RH publishedTRCMDedekindFamily :=
  A_TIERABLE_EXACT_TRCM_DEDEKIND_RH

/-- The target is derived rather than stored in either endpoint package. -/
example : GRAND_RH_PLUS exactProjectLanglandsFamily :=
  A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS

/-- The full structural consequence bundle remains available. -/
example :
    GRAND_RH_PLUS exactProjectLanglandsFamily ∧
    FamilyAllSlopeQQRH exactProjectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH exactProjectLanglandsFamily ∧
    FamilyCayleyZeroLoss
      exactCayleyIdentities exactProjectLanglandsFamily ∧
    FamilyCayleySaturation
      exactCayleyIdentities exactProjectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      exactCayleyIdentities exactProjectLanglandsFamily :=
  A_TIERABLE_EXACT_ENDPOINT_FORMAL_PROPERTY_CLOSURE

/-
Audit goals:

* the registered endpoint definition exposes the exact pre-existing endpoint
  axioms rather than a fresh monolithic inhabitant;
* the generic TR/CM bridge theorem is axiom-clean apart from standard Lean
  foundations;
* the selected capstone exposes only the exact registered Cayley endpoint, the
  published TR/CM endpoint package, and `trcmPositiveReductionEndpoint`;
* the old `projectEndpointAssembly`, `potentiallyATierableConditions`, and
  `selectedFamilyToPublishedTRCM` placeholders are absent from the capstone.
-/
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.registeredNativeEndpointBatch
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.registeredProjectEndpoints
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.A_TIERABLE_REGISTERED_PROJECT_ENDPOINTS
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.GRAND_RH_PLUS_OF_TRCM_POSITIVE_REDUCTION
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.A_TIERABLE_EXACT_TRCM_DEDEKIND_RH
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.exactFormalProperties
#print axioms LanglandsAssembly.ExactATierableEndpointReuseAssembly.A_TIERABLE_EXACT_ENDPOINT_FORMAL_PROPERTY_CLOSURE

end LanglandsAssembly
