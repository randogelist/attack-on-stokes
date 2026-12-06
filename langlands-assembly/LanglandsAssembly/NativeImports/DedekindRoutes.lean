import LanglandsAssembly.SoftATierGrandRHInvestigation

/-!
# Strict parameterized Dedekind route interface

This module exposes the four explicit Dedekind-to-Grand-RH construction routes
without importing selected route inhabitants into theorem dependencies.  The
optional Riemann/QQRH extension is deliberately excluded because it consumes a
copied endpoint axiom.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural

/-- Four explicit constructive routes to the Cayley transport node. -/
abbrev DedekindForwardRoute
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) :=
  SoftATierGrandRHInvestigation.ForwardRoute A K F

/-- Families plus one explicit forward route, with no RH-level inhabitant. -/
abbrev DedekindRouteConditions (A : IdentityPackage) :=
  SoftATierGrandRHInvestigation.InvestigationConditions A

/-- Proof-carrying result of one explicit route and one explicit Dedekind-RH
proof. -/
abbrev DedekindRouteCertificate
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) :=
  SoftATierGrandRHInvestigation.InvestigationCertificate A K F

/-- Any explicit route transports an explicit Dedekind-RH proof to Grand RH. -/
theorem DEDEKIND_ROUTE_TO_GRAND_RH_PLUS
    {A : IdentityPackage}
    (C : DedekindRouteConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily :=
  SoftATierGrandRHInvestigation.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE
    C hDedekind

/-- Build the complete route certificate with all target-family structural
consequences. -/
theorem DEDEKIND_ROUTE_CERTIFICATE
    {A : IdentityPackage}
    (C : DedekindRouteConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    DedekindRouteCertificate A C.dedekindFamily C.langlandsFamily :=
  SoftATierGrandRHInvestigation.certificateOfConditions C hDedekind

/-- A reverse subfamily embedding upgrades the explicit forward route to the
complete Dedekind/Grand equivalence chain. -/
theorem DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN
    {A : IdentityPackage}
    {C : DedekindRouteConditions A}
    (E : SoftATierGrandRHInvestigation.EquivalenceExtension C) :
    DedekindGrandRHFullEquivalenceChain
      A C.dedekindFamily C.langlandsFamily :=
  E.fullEquivalenceChain

end LanglandsAssembly.NativeImports
