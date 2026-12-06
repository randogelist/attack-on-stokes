import LanglandsAssembly.ATierableDirichletGRHIdentities
import LanglandsAssembly.DedekindGrandRHRiemannChain
import LanglandsAssembly.NativeImports.DedekindRoutes
import LanglandsAssembly.NativeImports.GrandRH

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierGrandRHInvestigation

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-!
# Legacy GrandRH-plus investigation compatibility surface

The route, route-condition, certificate, and reverse-equivalence constructions
now live in `NativeImports.DedekindRoutes`.  This module retains their
historical names and the two genuinely legacy optional extensions:

* the Riemann/QQRH extension, which consumes the copied QQRH endpoint;
* the selected Dirichlet extension, which consumes the copied identity package.
-/

/-- Compatibility alias for the strict four-route type. -/
abbrev ForwardRoute := NativeImports.DedekindForwardRoute

namespace ForwardRoute

variable {A : IdentityPackage} {K : DedekindFamily}
  {F : LanglandsFamily}

/-- Compatibility projection to the strict Cayley transport. -/
def toCayleyTransport
    (route : ForwardRoute A K F) : DedekindCayleyTransport A K F :=
  NativeImports.DedekindForwardRoute.toCayleyTransport route

end ForwardRoute

/-- Compatibility alias for the strict route-condition package. -/
abbrev InvestigationConditions := NativeImports.DedekindRouteConditions

/-- Dedekind RH closes GrandRH-plus through any explicit route. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily :=
  NativeImports.DEDEKIND_ROUTE_TO_GRAND_RH_PLUS C hDedekind

/-- Compatibility alias for the strict proof-carrying route certificate. -/
abbrev InvestigationCertificate := NativeImports.DedekindRouteCertificate

/-- Build the complete minimal route certificate. -/
def certificateOfConditions
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    InvestigationCertificate A C.dedekindFamily C.langlandsFamily :=
  NativeImports.DEDEKIND_ROUTE_CERTIFICATE C hDedekind

/-- Compatibility alias for the optional reverse embedding. -/
abbrev EquivalenceExtension := NativeImports.DedekindRouteEquivalenceExtension

namespace EquivalenceExtension

variable {A : IdentityPackage} {C : InvestigationConditions A}

/-- A forward route plus a reverse embedding yields the complete chain. -/
def fullEquivalenceChain
    (E : EquivalenceExtension C) :
    DedekindGrandRHFullEquivalenceChain
      A C.dedekindFamily C.langlandsFamily :=
  NativeImports.DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN E

end EquivalenceExtension

/-- Optional same-family reduction from GrandRH-plus to literal Mathlib RH. -/
structure RiemannExtension
    {A : IdentityPackage} (C : InvestigationConditions A) where
  specialization : GrandRHPlusRiemannSpecialization C.langlandsFamily

/-- Riemann-side formal consequences available under the explicit
specialization.  This remains legacy because the native QQRH fields below use
the copied project endpoint. -/
structure RiemannFormalProperties
    (A : IdentityPackage) (F : LanglandsFamily) where
  family : NativeImports.GrandRHFormalProperties A F
  nativeRH : _root_.RiemannHypothesis
  hxy : ∀ X Y : ℕ, ATierHXY.HXY X Y
  h00 : ATierHXY.H00
  banachExt : ATierHXY.BanachExt
  hilbertRep : ATierHXY.HilbertRep
  holExt : ATierHXY.HolExt
  nativeAllSlopeQQRH : AllSlopeQQRH
  nativeCofinalSlopeQQRH : CofinalSlopeQQRH
  nativeAllSlopePositivity :
    AllSlopePositivity
      ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.angularProfile
  golPhiCayleyZeroLoss : ATierCayley.GolPhiCayleyZeroLoss
  zetaCayleyZeroLoss : ATierCayley.ZetaCayleyZeroLoss
  golPhiCayleySaturation : ATierCayley.GolPhiCayleySaturation
  golPhiCayleyUnitEnergyPreservation :
    ATierCayley.GolPhiCayleyUnitEnergyPreservation

/-- Export the legacy Riemann-side atlas from the strict route closure and the
explicit same-family specialization. -/
def riemannFormalPropertiesOfConditions
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (R : RiemannExtension C)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    RiemannFormalProperties A C.langlandsFamily := by
  have hGrand : GRAND_RH_PLUS C.langlandsFamily :=
    DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE C hDedekind
  have hRH : _root_.RiemannHypothesis :=
    R.specialization.nativeRH_of_grandRHPlus hGrand
  exact
    { family := NativeImports.GRAND_RH_FORMAL_PROPERTIES A hGrand
      nativeRH := hRH
      hxy := fun X Y => (ATierHXY.HXY_iff_nativeRH X Y).2 hRH
      h00 := ATierHXY.H00_iff_nativeRH.2 hRH
      banachExt := ATierHXY.nativeRH_iff_banachExt.1 hRH
      hilbertRep := ATierHXY.nativeRH_iff_hilbertRep.1 hRH
      holExt := ATierHXY.nativeRH_iff_holExt.1 hRH
      nativeAllSlopeQQRH :=
        ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.rh_iff_allSlope.1 hRH
      nativeCofinalSlopeQQRH :=
        ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.rh_iff_cofinalSlope.1 hRH
      nativeAllSlopePositivity :=
        ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.rh_iff_allSlopePositivity.1 hRH
      golPhiCayleyZeroLoss := ATierCayley.golPhiZeroLoss_iff_nativeRH.2 hRH
      zetaCayleyZeroLoss := ATierCayley.zetaZeroLoss_iff_nativeRH.2 hRH
      golPhiCayleySaturation := ATierCayley.saturation_iff_nativeRH.2 hRH
      golPhiCayleyUnitEnergyPreservation :=
        ATierCayley.unitEnergyPreservation_iff_nativeRH.2 hRH }

/-- The selected copied Dirichlet-GRH identity package. -/
abbrev dirichletIdentities :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  ATierableDirichletGRHIdentities.A_TIERABLE_DIRICHLET_GRH_IDENTITIES

/-- The sole extra proposition needed to turn literal RH into the selected
all-character Dirichlet-GRH atlas. -/
structure DirichletLiftExtension where
  generalizedCayleyLift :
    dirichletIdentities.frontier.generalizedCayleyLift

/-- Legacy selected Dirichlet-GRH consequences. -/
structure DirichletFormalProperties where
  primitiveGRH : dirichletIdentities.closure.primitiveGRH
  textbookGRH : dirichletIdentities.closure.textbookGRH
  dirichletLZerosOnLine : dirichletIdentities.closure.dirichletLZerosOnLine
  finiteDirichletFactorizationGRH :
    dirichletIdentities.closure.finiteDirichletFactorizationGRH
  generalizedDirichletCayleyZeroLoss :
    dirichletIdentities.closure.generalizedDirichletCayleyZeroLoss
  generalizedDirichletCayleySaturation :
    dirichletIdentities.closure.generalizedDirichletCayleySaturation
  generalizedDirichletCayleyUnitEnergyPreservation :
    dirichletIdentities.closure.generalizedDirichletCayleyUnitEnergyPreservation
  completedPairSlitThetaCriticalZeroFree :
    dirichletIdentities.closure.completedPairSlitThetaCriticalZeroFree
  completedPairSlitThetaCriticalLogDerivativeTotal :
    dirichletIdentities.closure.completedPairSlitThetaCriticalLogDerivativeTotal
  completedPairActualCayleyObservableCriticalTotal :
    dirichletIdentities.closure.completedPairActualCayleyObservableCriticalTotal

/-- Derive the selected Dirichlet-GRH closure atlas from explicit RH and lift. -/
def dirichletFormalPropertiesOfNativeRH
    (D : DirichletLiftExtension)
    (hRH : _root_.RiemannHypothesis) :
    DirichletFormalProperties := by
  have hPrimitive : dirichletIdentities.closure.primitiveGRH :=
    (dirichletIdentities.frontier.generalizedCayleyLift_iff_rh_implies_primitiveGRH.1
      D.generalizedCayleyLift) hRH
  have hTextbook : dirichletIdentities.closure.textbookGRH :=
    dirichletIdentities.closure.primitiveGRH_iff_textbookGRH.1 hPrimitive
  have hZeros : dirichletIdentities.closure.dirichletLZerosOnLine :=
    dirichletIdentities.closure.textbookGRH_iff_dirichletLZerosOnLine.1 hTextbook
  exact
    { primitiveGRH := hPrimitive
      textbookGRH := hTextbook
      dirichletLZerosOnLine := hZeros
      finiteDirichletFactorizationGRH :=
        dirichletIdentities.closure.dirichletLZerosOnLine_iff_finiteFactorizationGRH.1 hZeros
      generalizedDirichletCayleyZeroLoss :=
        dirichletIdentities.closure.cayleyZeroLoss_iff_primitiveGRH.2 hPrimitive
      generalizedDirichletCayleySaturation :=
        dirichletIdentities.closure.cayleySaturation_iff_primitiveGRH.2 hPrimitive
      generalizedDirichletCayleyUnitEnergyPreservation :=
        dirichletIdentities.closure.cayleyUnitEnergy_iff_primitiveGRH.2 hPrimitive
      completedPairSlitThetaCriticalZeroFree :=
        dirichletIdentities.closure.completedPairZeroFree_iff_primitiveGRH.2 hPrimitive
      completedPairSlitThetaCriticalLogDerivativeTotal :=
        dirichletIdentities.closure.completedPairLogDerivativeTotal_iff_primitiveGRH.2 hPrimitive
      completedPairActualCayleyObservableCriticalTotal :=
        dirichletIdentities.closure.completedPairCayleyTotal_iff_primitiveGRH.2 hPrimitive }

/-- Complete optional legacy investigation bundle. -/
structure ExtendedInvestigationProperties
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  certificate : InvestigationCertificate A K F
  riemann : RiemannFormalProperties A F
  dirichlet : DirichletFormalProperties

/-- Combine the strict route certificate with the two explicit legacy
extensions. -/
def extendedInvestigationPropertiesOfConditions
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (R : RiemannExtension C)
    (D : DirichletLiftExtension)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    ExtendedInvestigationProperties
      A C.dedekindFamily C.langlandsFamily := by
  let hRiemann : RiemannFormalProperties A C.langlandsFamily :=
    riemannFormalPropertiesOfConditions C R hDedekind
  exact
    { certificate := certificateOfConditions C hDedekind
      riemann := hRiemann
      dirichlet := dirichletFormalPropertiesOfNativeRH D hRiemann.nativeRH }

/-- The selected positive-reduction route already registered by the project. -/
def selectedForwardRoute :
    ForwardRoute cayleyIdentities selectedDedekindFamily selectedLanglandsFamily :=
  .positiveReduction actualPositiveDedekindCayleyReduction

/-- Selected minimal route object; it introduces no additional axiom. -/
def selectedInvestigationConditions :
    InvestigationConditions cayleyIdentities where
  dedekindFamily := selectedDedekindFamily
  langlandsFamily := selectedLanglandsFamily
  route := selectedForwardRoute

/-- Historical selected route-level closure. -/
theorem SOFT_A_TIER_ROUTE_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE selectedInvestigationConditions

/-- Historical selected proof-carrying route certificate. -/
theorem SOFT_A_TIER_INVESTIGATION_CERTIFICATE
    (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    InvestigationCertificate
      cayleyIdentities selectedDedekindFamily selectedLanglandsFamily :=
  certificateOfConditions selectedInvestigationConditions hDedekind

end SoftATierGrandRHInvestigation
end LanglandsAssembly
