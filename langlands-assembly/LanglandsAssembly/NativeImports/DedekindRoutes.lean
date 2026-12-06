import LanglandsAssembly.DedekindGrandRHFullChain
import LanglandsAssembly.NativeImports.GrandRH

/-!
# Strict parameterized Dedekind route interface

This module reconstructs the four explicit Dedekind-to-Grand-RH routes and
their proof-carrying certificate directly from the lower Cayley transport
structures.  It imports no `SoftATier...` implementation module.  The optional
Riemann/QQRH extension remains excluded because it consumes a copied endpoint
axiom.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural

/-- Four explicit constructive routes to the Cayley transport node. -/
inductive DedekindForwardRoute
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) : Type
  | positiveReduction
      (reduction : PositiveDedekindCayleyReduction A K F)
  | realPartZeroCover
      (cover : DedekindRealPartZeroCover K F)
  | exactZeroCover
      (cover : DedekindExactZeroCover K F)
  | finitePositiveDecomposition
      (decomposition : FinitePositiveDedekindCayleyDecomposition A K F)

namespace DedekindForwardRoute

variable {A : IdentityPackage} {K : DedekindFamily}
  {F : LanglandsFamily}

/-- Every explicit route reduces canonically to the same Cayley transport
node. -/
def toCayleyTransport :
    DedekindForwardRoute A K F → DedekindCayleyTransport A K F
  | .positiveReduction reduction => reduction.toCayleyTransport
  | .realPartZeroCover cover => cover.toCayleyTransport A
  | .exactZeroCover cover => cover.toRealPartZeroCover.toCayleyTransport A
  | .finitePositiveDecomposition decomposition =>
      decomposition.toCayleyTransport

end DedekindForwardRoute

/-- Families plus one explicit forward route, with no RH-level inhabitant. -/
structure DedekindRouteConditions (A : IdentityPackage) where
  dedekindFamily : DedekindFamily
  langlandsFamily : LanglandsFamily
  route : DedekindForwardRoute A dedekindFamily langlandsFamily

/-- Proof-carrying result of one explicit route and one explicit Dedekind-RH
proof. -/
structure DedekindRouteCertificate
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  sourceRH : DEDEKIND_RH K
  sourceCayleyZeroLoss : DedekindCayleyZeroLoss A K
  transport : DedekindCayleyTransport A K F
  targetFormalProperties : GrandRHFormalProperties A F

/-- Optional reverse datum upgrading a forward route to the complete
Dedekind/Grand equivalence chain. -/
structure DedekindRouteEquivalenceExtension
    {A : IdentityPackage} (C : DedekindRouteConditions A) where
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding C.dedekindFamily C.langlandsFamily

/-- Any explicit route transports an explicit Dedekind-RH proof to Grand RH. -/
theorem DEDEKIND_ROUTE_TO_GRAND_RH_PLUS
    {A : IdentityPackage}
    (C : DedekindRouteConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily := by
  apply (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A C.langlandsFamily).2
  exact C.route.toCayleyTransport.forward
    ((DEDEKIND_RH_iff_cayleyZeroLoss A C.dedekindFamily).1 hDedekind)

/-- Build the complete route certificate with all target-family structural
consequences. -/
theorem DEDEKIND_ROUTE_CERTIFICATE
    {A : IdentityPackage}
    (C : DedekindRouteConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    DedekindRouteCertificate A C.dedekindFamily C.langlandsFamily where
  sourceRH := hDedekind
  sourceCayleyZeroLoss :=
    (DEDEKIND_RH_iff_cayleyZeroLoss A C.dedekindFamily).1 hDedekind
  transport := C.route.toCayleyTransport
  targetFormalProperties :=
    GRAND_RH_FORMAL_PROPERTIES A
      (DEDEKIND_ROUTE_TO_GRAND_RH_PLUS C hDedekind)

/-- A reverse subfamily embedding upgrades the explicit forward route to the
complete Dedekind/Grand equivalence chain. -/
theorem DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN
    {A : IdentityPackage}
    {C : DedekindRouteConditions A}
    (E : DedekindRouteEquivalenceExtension C) :
    DedekindGrandRHFullEquivalenceChain
      A C.dedekindFamily C.langlandsFamily :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    A C.route.toCayleyTransport E.dedekindSubfamilyEmbedding

end LanglandsAssembly.NativeImports
