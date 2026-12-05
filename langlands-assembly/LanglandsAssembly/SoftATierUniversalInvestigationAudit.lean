import LanglandsAssembly.SoftATierUniversalInvestigation

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open SoftATierUniversalInvestigation

/-!
# Soft A-Tier Universal investigation audit

The generic constructors below take their bridge data as ordinary arguments.
The selected surface may depend on the copied Cayley identity endpoint and the
two visible forward-condition packages, but it must not use a direct
GrandRH-plus axiom, a direct Universal-RH-plus axiom, the registered Dedekind-RH
inhabitant, or the optional reverse-equivalence package.
-/

/-- The Grand route is recovered from arbitrary forward conditions. -/
example
    (A : IdentityPackage) (C : ForwardConditions A) :
    SoftATierGrandRHInvestigation.ForwardRoute
      A C.dedekindFamily C.langlandsFamily :=
  grandRouteOfConditions C

/-- The generic surface exists before any RH premise is supplied. -/
example
    (A : IdentityPackage) (C : ForwardConditions A) :
    InvestigationSurface A :=
  InvestigationSurface.ofConditions C

/-- A certificate is produced only after the explicit Dedekind-RH premise. -/
example
    (A : IdentityPackage) (C : ForwardConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    InvestigationCertificate A C :=
  certificateOfConditions C hDedekind

/-- The selected surface exists without proving Dedekind RH. -/
example : Nonempty (InvestigationSurface cayleyIdentities) :=
  SOFT_A_TIER_UNIVERSAL_INVESTIGATION_SURFACE

/-- Exact selected certificate type. -/
example
    (hDedekind :
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    InvestigationCertificate
      cayleyIdentities
      PotentiallyATierableUniversalClosure.
        selectedConditionalFormalClosureConditions :=
  SOFT_A_TIER_UNIVERSAL_INVESTIGATION_CERTIFICATE hDedekind

/-- The certificate projects the full formal-property bundle. -/
example
    (hDedekind :
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    SoftATierUniversalClosure.SelectedFormalProperties :=
  SOFT_A_TIER_UNIVERSAL_INVESTIGATION_PROPERTIES hDedekind

/-- The certificate retains the intermediate Grand proof-carrying object. -/
example
    (hDedekind :
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    SoftATierGrandRHInvestigation.InvestigationCertificate
      cayleyIdentities
      PotentiallyATierableGrandRHClosure.selectedDedekindFamily
      PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  (SOFT_A_TIER_UNIVERSAL_INVESTIGATION_CERTIFICATE hDedekind).
    grandCertificate

#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.grandRouteOfConditions
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.grandConditionsOfConditions
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.certificateOfConditions
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.InvestigationSurface.ofConditions
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.SOFT_A_TIER_UNIVERSAL_CERTIFICATE_OF_CONDITIONS
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.selectedInvestigationSurface
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.SOFT_A_TIER_UNIVERSAL_INVESTIGATION_SURFACE
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.SOFT_A_TIER_UNIVERSAL_INVESTIGATION_CERTIFICATE
#print axioms LanglandsAssembly.SoftATierUniversalInvestigation.SOFT_A_TIER_UNIVERSAL_INVESTIGATION_PROPERTIES
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension

end LanglandsAssembly
