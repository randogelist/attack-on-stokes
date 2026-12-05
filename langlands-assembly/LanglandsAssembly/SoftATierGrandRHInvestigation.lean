import LanglandsAssembly.ATierableDirichletGRHIdentities
import LanglandsAssembly.DedekindGrandRHRiemannChain
import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierGrandRHInvestigation

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure
open SoftATierGrandRHClosure

/-!
# Soft A-Tier GrandRH-plus investigation atlas

This module keeps the Soft A-Tier evidence boundary explicit while exposing the
formal structures needed for further investigation.

The minimal route object contains no `DEDEKIND_RH`, `GRAND_RH_PLUS`, or
`RiemannHypothesis` inhabitant.  Dedekind RH remains an explicit theorem
premise.  Four constructive forward routes are admitted:

* positive Cayley-defect reduction;
* matching-real-part zero cover;
* exact zero cover;
* finite positive Cayley-defect decomposition.

Optional extensions are separated from the minimal closure:

* a Dedekind subfamily embedding upgrades the implication to the full
  Dedekind--GrandRH equivalence chain;
* a same-family GrandRH-to-Riemann specialization exports the Riemann, H_XY,
  native QQRH, and Riemann-Cayley consequences;
* an explicit cross-character Dirichlet lift exports the copied Dirichlet-GRH
  identity atlas.

None of those optional fields is silently inserted into the selected Soft
A-Tier closure.
-/

/-- One of the four constructive routes from Dedekind zero loss to family zero loss. -/
inductive ForwardRoute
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

namespace ForwardRoute

variable {A : IdentityPackage} {K : DedekindFamily}
  {F : LanglandsFamily}

/-- Every admitted route reduces canonically to the exact Cayley transport node. -/
def toCayleyTransport :
    ForwardRoute A K F → DedekindCayleyTransport A K F
  | .positiveReduction reduction => reduction.toCayleyTransport
  | .realPartZeroCover cover => cover.toCayleyTransport A
  | .exactZeroCover cover => cover.toRealPartZeroCover.toCayleyTransport A
  | .finitePositiveDecomposition decomposition =>
      decomposition.toCayleyTransport

end ForwardRoute

/--
Minimal Soft A-Tier investigation conditions.  The structure stores only
families and one constructive forward route; it stores no RH-level proposition.
-/
structure InvestigationConditions (A : IdentityPackage) where
  dedekindFamily : DedekindFamily
  langlandsFamily : LanglandsFamily
  route : ForwardRoute A dedekindFamily langlandsFamily

/-- Dedekind RH closes GrandRH-plus through any admitted route. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily := by
  apply (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A C.langlandsFamily).2
  exact C.route.toCayleyTransport.forward
    ((DEDEKIND_RH_iff_cayleyZeroLoss A C.dedekindFamily).1 hDedekind)

/--
A proof-carrying investigation object produced only after the explicit
Dedekind-RH premise is supplied.
-/
structure InvestigationCertificate
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  sourceRH : DEDEKIND_RH K
  sourceCayleyZeroLoss : DedekindCayleyZeroLoss A K
  transport : DedekindCayleyTransport A K F
  targetFormalProperties : FormalProperties A F

/-- Build the complete minimal investigation certificate from one route. -/
def certificateOfConditions
    {A : IdentityPackage}
    (C : InvestigationConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    InvestigationCertificate A C.dedekindFamily C.langlandsFamily where
  sourceRH := hDedekind
  sourceCayleyZeroLoss :=
    (DEDEKIND_RH_iff_cayleyZeroLoss A C.dedekindFamily).1 hDedekind
  transport := C.route.toCayleyTransport
  targetFormalProperties :=
    formalPropertiesOfGrandRHPlus A
      (DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE C hDedekind)

/-- Optional reverse datum that upgrades a forward route to the full equivalence chain. -/
structure EquivalenceExtension
    {A : IdentityPackage} (C : InvestigationConditions A) where
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding C.dedekindFamily C.langlandsFamily

namespace EquivalenceExtension

variable {A : IdentityPackage} {C : InvestigationConditions A}

/-- A forward route plus a reverse embedding yields the complete four-node chain. -/
def fullEquivalenceChain
    (E : EquivalenceExtension C) :
    DedekindGrandRHFullEquivalenceChain
      A C.dedekindFamily C.langlandsFamily :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    A C.route.toCayleyTransport E.dedekindSubfamilyEmbedding

end EquivalenceExtension

/-- Optional same-family reduction from GrandRH-plus to literal Mathlib RH. -/
structure RiemannExtension
    {A : IdentityPackage} (C : InvestigationConditions A) where
  specialization : GrandRHPlusRiemannSpecialization C.langlandsFamily

/-- Riemann-side formal consequences available under the explicit specialization. -/
structure RiemannFormalProperties
    (A : IdentityPackage) (F : LanglandsFamily) where
  family : FormalProperties A F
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

/-- Export the Riemann-side atlas from the same route and Dedekind-RH premise. -/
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
    { family := formalPropertiesOfGrandRHPlus A hGrand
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
        ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT
          .rh_iff_allSlopePositivity.1 hRH
      golPhiCayleyZeroLoss :=
        ATierCayley.golPhiZeroLoss_iff_nativeRH.2 hRH
      zetaCayleyZeroLoss :=
        ATierCayley.zetaZeroLoss_iff_nativeRH.2 hRH
      golPhiCayleySaturation :=
        ATierCayley.saturation_iff_nativeRH.2 hRH
      golPhiCayleyUnitEnergyPreservation :=
        ATierCayley.unitEnergyPreservation_iff_nativeRH.2 hRH }

/-- The copied A-Tierable Dirichlet-GRH identity package. -/
abbrev dirichletIdentities :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  ATierableDirichletGRHIdentities.A_TIERABLE_DIRICHLET_GRH_IDENTITIES

/--
The sole extra proposition needed to turn literal RH into the copied
all-character Dirichlet-GRH atlas.
-/
structure DirichletLiftExtension where
  generalizedCayleyLift :
    dirichletIdentities.frontier.generalizedCayleyLift

/-- Dirichlet-GRH consequences derived from RH and the explicit cross-character lift. -/
structure DirichletFormalProperties where
  primitiveGRH : dirichletIdentities.closure.primitiveGRH
  textbookGRH : dirichletIdentities.closure.textbookGRH
  dirichletLZerosOnLine :
    dirichletIdentities.closure.dirichletLZerosOnLine
  finiteDirichletFactorizationGRH :
    dirichletIdentities.closure.finiteDirichletFactorizationGRH
  generalizedDirichletCayleyZeroLoss :
    dirichletIdentities.closure.generalizedDirichletCayleyZeroLoss
  generalizedDirichletCayleySaturation :
    dirichletIdentities.closure.generalizedDirichletCayleySaturation
  generalizedDirichletCayleyUnitEnergyPreservation :
    dirichletIdentities.closure
      .generalizedDirichletCayleyUnitEnergyPreservation
  completedPairSlitThetaCriticalZeroFree :
    dirichletIdentities.closure.completedPairSlitThetaCriticalZeroFree
  completedPairSlitThetaCriticalLogDerivativeTotal :
    dirichletIdentities.closure
      .completedPairSlitThetaCriticalLogDerivativeTotal
  completedPairActualCayleyObservableCriticalTotal :
    dirichletIdentities.closure
      .completedPairActualCayleyObservableCriticalTotal

/-- Derive the complete copied Dirichlet-GRH closure atlas. -/
def dirichletFormalPropertiesOfNativeRH
    (D : DirichletLiftExtension)
    (hRH : _root_.RiemannHypothesis) :
    DirichletFormalProperties := by
  have hPrimitive : dirichletIdentities.closure.primitiveGRH :=
    (dirichletIdentities.frontier
      .generalizedCayleyLift_iff_rh_implies_primitiveGRH.1
        D.generalizedCayleyLift) hRH
  have hTextbook : dirichletIdentities.closure.textbookGRH :=
    dirichletIdentities.closure.primitiveGRH_iff_textbookGRH.1 hPrimitive
  have hZeros : dirichletIdentities.closure.dirichletLZerosOnLine :=
    dirichletIdentities.closure.textbookGRH_iff_dirichletLZerosOnLine.1
      hTextbook
  exact
    { primitiveGRH := hPrimitive
      textbookGRH := hTextbook
      dirichletLZerosOnLine := hZeros
      finiteDirichletFactorizationGRH :=
        dirichletIdentities.closure
          .dirichletLZerosOnLine_iff_finiteFactorizationGRH.1 hZeros
      generalizedDirichletCayleyZeroLoss :=
        dirichletIdentities.closure.cayleyZeroLoss_iff_primitiveGRH.2
          hPrimitive
      generalizedDirichletCayleySaturation :=
        dirichletIdentities.closure.cayleySaturation_iff_primitiveGRH.2
          hPrimitive
      generalizedDirichletCayleyUnitEnergyPreservation :=
        dirichletIdentities.closure.cayleyUnitEnergy_iff_primitiveGRH.2
          hPrimitive
      completedPairSlitThetaCriticalZeroFree :=
        dirichletIdentities.closure.completedPairZeroFree_iff_primitiveGRH.2
          hPrimitive
      completedPairSlitThetaCriticalLogDerivativeTotal :=
        dirichletIdentities.closure
          .completedPairLogDerivativeTotal_iff_primitiveGRH.2 hPrimitive
      completedPairActualCayleyObservableCriticalTotal :=
        dirichletIdentities.closure.completedPairCayleyTotal_iff_primitiveGRH.2
          hPrimitive }

/-- Complete optional investigation bundle beyond the minimal Soft A-Tier closure. -/
structure ExtendedInvestigationProperties
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  certificate : InvestigationCertificate A K F
  riemann : RiemannFormalProperties A F
  dirichlet : DirichletFormalProperties

/--
Combine one constructive route, one same-family Riemann specialization, and one
explicit cross-character lift.  Dedekind RH remains the sole root premise.
-/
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
      dirichlet :=
        dirichletFormalPropertiesOfNativeRH D hRiemann.nativeRH }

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

/-- Selected route-level Soft A-Tier closure. -/
theorem SOFT_A_TIER_ROUTE_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE selectedInvestigationConditions

/--
Selected proof-carrying investigation certificate.  It remains conditional on
an explicit Dedekind-RH argument and carries all six family-level properties.
-/
theorem SOFT_A_TIER_INVESTIGATION_CERTIFICATE
    (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    InvestigationCertificate
      cayleyIdentities selectedDedekindFamily selectedLanglandsFamily :=
  certificateOfConditions selectedInvestigationConditions hDedekind

end SoftATierGrandRHInvestigation
end LanglandsAssembly
