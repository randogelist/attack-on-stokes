import LanglandsAssembly.SoftATierExactPLSIReplacementSpine

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIReplacementSpine

/-!
# Exact PLSI replacement spine audit

The generic replacement spine takes three reverse interfaces as ordinary Lean
arguments. It does not assert an inhabitant of those interfaces and does not add
an RH, conservation, Ramanujan, AHVRPNT-exhaustion, or finite-arithmetic target
axiom.
-/

/-- The concrete local reverse bridge is sufficient for Ramanujan -> Grand RH. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (B : GlobalZeroDominationByLocalSatake F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GLOBAL_ZERO_DOMINATION F S B

/-- The three reverse conditions close the Dedekind endpoint equivalence. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    DEDEKIND_RH dedekindFamily ↔ GRAND_RH_PLUS langlandsFamily :=
  DEDEKIND_RH_IFF_GRAND_RH_PLUS M R

/-- The same conditions close the Universal endpoint equivalence. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS langlandsFamily :=
  UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS M R

/-- Local Ramanujan becomes an exact replacement node. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL M R

/-- The complete replacement equivalence atlas is theorem-parametric. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    ReplacementEquivalenceAtlas M :=
  replacementEquivalenceAtlas M R

/-- Any admitted replacement anchor reconstructs selected GrandRH-plus. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : ReplacementAnchor M) :
    GRAND_RH_PLUS langlandsFamily :=
  grandRHPlusOfAnchor M R h

/-- Any replacement anchor reconstructs the complete exact master bundle. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : ReplacementAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfAnchor M R h

/-- In particular, Ramanujan alone becomes a complete master anchor under the
three reverse interfaces. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : RAMANUJAN_GL M.satake) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfAnchor M R (.ramanujan h)

/-- The finite prime--Laguerre condition remains another complete anchor. -/
example
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : FiniteArithmeticBound M.arithmeticData) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfAnchor M R (.finiteArithmetic h)

/- Generic composition should expose no selected reverse-condition axiom. -/
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GLOBAL_ZERO_DOMINATION
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.DEDEKIND_RH_IFF_GRAND_RH_PLUS
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.GRAND_RH_PLUS_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.replacementEquivalenceAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.grandRHPlusOfAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIReplacementSpine.formalPropertiesOfAnchor

end LanglandsAssembly
