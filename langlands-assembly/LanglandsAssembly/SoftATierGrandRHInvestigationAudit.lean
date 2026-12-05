import LanglandsAssembly.SoftATierGrandRHInvestigation

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure
open SoftATierGrandRHInvestigation

/-!
# Soft A-Tier GrandRH-plus investigation audit

The generic route closure is theorem-parametric in all mathematical data.  The
selected route projects from the existing potentially-A-Tierable condition
package and retains Dedekind RH as an explicit theorem premise.

The Riemann and Dirichlet extensions remain ordinary explicit arguments.  They
are not dependencies of the selected minimal certificate.
-/

/-- Every registered route constructor reduces to the same Cayley transport node. -/
example
    (A : IdentityPackage) (K : DedekindFamily) (F : LanglandsFamily)
    (route : ForwardRoute A K F) :
    DedekindCayleyTransport A K F :=
  route.toCayleyTransport

/-- Any route gives the conditional GrandRH-plus closure. -/
example
    (A : IdentityPackage) (C : InvestigationConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      GRAND_RH_PLUS C.langlandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE C

/-- The selected route is still conditional on Dedekind RH. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  SOFT_A_TIER_ROUTE_CLOSURE

/-- The selected proof-carrying certificate exposes the exact transport. -/
example (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    InvestigationCertificate
      cayleyIdentities selectedDedekindFamily selectedLanglandsFamily :=
  SOFT_A_TIER_INVESTIGATION_CERTIFICATE hDedekind

/-- A reverse embedding is optional and upgrades a route to the full chain. -/
example
    (A : IdentityPackage) (C : InvestigationConditions A)
    (E : EquivalenceExtension C) :
    DedekindGrandRHFullEquivalenceChain
      A C.dedekindFamily C.langlandsFamily :=
  E.fullEquivalenceChain

/-- The Riemann extension is explicit and produces the full Riemann-side atlas. -/
example
    (A : IdentityPackage) (C : InvestigationConditions A)
    (R : RiemannExtension C)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    RiemannFormalProperties A C.langlandsFamily :=
  riemannFormalPropertiesOfConditions C R hDedekind

/-- The cross-character lift is explicit and produces the copied GRH atlas. -/
example
    (D : DirichletLiftExtension)
    (hRH : _root_.RiemannHypothesis) :
    DirichletFormalProperties :=
  dirichletFormalPropertiesOfNativeRH D hRH

/-- All optional investigation layers compose without changing the root premise. -/
example
    (A : IdentityPackage) (C : InvestigationConditions A)
    (R : RiemannExtension C) (D : DirichletLiftExtension) :
    DEDEKIND_RH C.dedekindFamily →
      ExtendedInvestigationProperties
        A C.dedekindFamily C.langlandsFamily :=
  extendedInvestigationPropertiesOfConditions C R D

/-
The generic route conversion and closure should contain no selected research
axiom.  The selected certificate should expose only the Cayley structural
adapter and the existing potentially-A-Tierable condition package.  The
extended constructor additionally exposes the copied A-Tierable H_XY, Cayley,
QQRH, and Dirichlet identity adapters because those consequences are requested.
-/
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.ForwardRoute.toCayleyTransport
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.certificateOfConditions
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.selectedInvestigationConditions
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.SOFT_A_TIER_ROUTE_CLOSURE
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.SOFT_A_TIER_INVESTIGATION_CERTIFICATE
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.riemannFormalPropertiesOfConditions
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.dirichletFormalPropertiesOfNativeRH
#print axioms LanglandsAssembly.SoftATierGrandRHInvestigation.extendedInvestigationPropertiesOfConditions

end LanglandsAssembly
