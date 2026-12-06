import AttackOnTPC.ConjecturalNativeEndpointEdges
import AttackOnTPC.ConjecturalProjectionAdmitted
import LanglandsAssembly.SoftATierExactPLSIFourierFrontier
import LanglandsAssembly.SoftATierExactPLSIRadialCompleteness
import LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness
import LanglandsAssembly.AHVRPNTMovingAbelClosure
import LanglandsAssembly.AHVRPNTFixedTailEventualClosure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open LanglandsAssembly
open LanglandsAssembly.ATierableAxiomEndpoints
open LanglandsAssembly.ATierableDirichletGRHIdentities
open LanglandsAssembly.ATierGrandRHStructural
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHFourierClosure
open LanglandsAssembly.GrandRHNativeCircle
open LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.SoftATierExactPLSIFourierFrontier
open LanglandsAssembly.SoftATierExactPLSIRadialCompleteness
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.ConjecturalClosure.ProjectAxioms

namespace AttackOnTPC.ConjecturalClosure.NativeEndpointAdmitted

/-!
Selected object-matching layer for the next TPC closure chain.

The project already supplies exact native endpoint objects: QQRH, H_XY,
Bernstein HVR, positive-resolvent HVR, principal AHVR, principal AHVRPNT,
Cayley packages, the Dirichlet identity atlas, a selected Dedekind-RH node,
and the exact PLSI/Fourier master package.  This module adds only the explicit
identifications needed to compare four of their scalar sequences with the TPC
shifted Hausdorff moments, plus the analytical package for the selected
factorial series.  None of those five assumptions asserts an edge witness.

The first assertion of a TPC-equivalent closure remains the inherited cofinal
shifted-Weil-margin route.  Equivalence receivers and the asserted network are
kept as separate declarations.
-/

axiom AX_TWIN_PRIME_FACTORIAL_ANALYTIC_MODEL :
  TwinPrimeFactorialAnalyticModel

abbrev selectedFactorialValue : ℝ := twinPrimeFactorialValue

abbrev registeredHVRBernstein : HVRBernsteinGrowth :=
  SoftATierExactPLSIFourierFrontier.exactHVRBernstein

abbrev registeredHVRResolvent : HVRPositiveResolvent :=
  SoftATierExactPLSIMasterClosure.exactHVR

abbrev registeredPrincipalAHVR : PrincipalAHVR :=
  SoftATierExactPLSIMasterClosure.exactAHVR

abbrev registeredPrincipalAHVRPNT : PrincipalAHVRPNT :=
  SoftATierExactPLSIMasterClosure.exactAHVRPNT

abbrev registeredQQRH : QQRHIdentification :=
  A_TIERABLE_QQRH_ENDPOINT

abbrev registeredHXY : HXYEndpointPackage :=
  A_TIERABLE_HXY_ENDPOINT

abbrev registeredCayleyClosure : CayleyClosureEndpointPackage :=
  A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT

abbrev registeredCayleyStructural :
    ATierGrandRHStructural.IdentityPackage :=
  A_TIERABLE_CAYLEY_STRUCTURAL_ENDPOINT.endpoint

abbrev registeredDirichletIdentities :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT

abbrev registeredDirichletClosure :
    ATierableDirichletGRHIdentities.ClosureIdentityPackage :=
  registeredDirichletIdentities.closure

abbrev registeredDirichletFrontier :
    ATierableDirichletGRHIdentities.FrontierIdentityPackage
      registeredDirichletClosure :=
  registeredDirichletIdentities.frontier

abbrev registeredDirichletHVR :
    ATierableDirichletGRHIdentities.HVRFrontierIdentityPackage
      registeredDirichletClosure registeredDirichletFrontier :=
  registeredDirichletIdentities.hvr

abbrev registeredFourierCore : CoreFourierAtlas masterBridge :=
  selectedCoreFourierAtlas

/-- The four object-matching conjectures.  Their fields are equalities of
already selected scalar sequences; they contain no TPC or positivity field. -/
axiom AX_TPC_BERNSTEIN_MOMENT_IDENTIFICATION :
  BernsteinMomentIdentification actualReadout registeredHVRBernstein

axiom AX_TPC_POSITIVE_HVR_MOMENT_IDENTIFICATION :
  PositiveHVRMomentIdentification actualReadout registeredHVRResolvent

axiom AX_TPC_PRINCIPAL_AHVR_TRACE_IDENTIFICATION :
  PrincipalAHVRTraceIdentification actualReadout registeredPrincipalAHVR

axiom AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION :
  PrincipalAHVRPNTZeroIdentification actualReadout registeredPrincipalAHVRPNT

abbrev registeredAHVRPNTTests : ℕ → TestFunction :=
  AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION.tests

/-! ## Consecutive TPC-equivalent analytic nodes -/

theorem TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE :
    TwinPrimeConjecture ↔ LiouvilleApproximation selectedFactorialValue :=
  TPC_IFF_FACTORIAL_MODEL_LIOUVILLE
    AX_TWIN_PRIME_FACTORIAL_ANALYTIC_MODEL

theorem TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE :
    TwinPrimeConjecture ↔ BernsteinRadiusOne registeredHVRBernstein :=
  TPC_IFF_BERNSTEIN_RADIUS_ONE actualReadout
    REGISTERED_ACTUAL_READOUT_EXACT registeredHVRBernstein
    AX_TPC_BERNSTEIN_MOMENT_IDENTIFICATION

theorem TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE :
    TwinPrimeConjecture ↔ PositiveHVRMomentEdge registeredHVRResolvent :=
  TPC_IFF_POSITIVE_HVR_MOMENT_EDGE actualReadout
    REGISTERED_ACTUAL_READOUT_EXACT registeredHVRResolvent
    AX_TPC_POSITIVE_HVR_MOMENT_IDENTIFICATION

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE :
    TwinPrimeConjecture ↔ PrincipalAHVRTraceEdge registeredPrincipalAHVR :=
  TPC_IFF_PRINCIPAL_AHVR_TRACE_EDGE actualReadout
    REGISTERED_ACTUAL_READOUT_EXACT registeredPrincipalAHVR
    AX_TPC_PRINCIPAL_AHVR_TRACE_IDENTIFICATION

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE :
    TwinPrimeConjecture ↔
      PrincipalAHVRPNTMomentClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests :=
  TPC_IFF_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE actualReadout
    REGISTERED_ACTUAL_READOUT_EXACT registeredPrincipalAHVRPNT
    AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION

theorem SELECTED_FACTORIAL_LIOUVILLE_IFF_SHIFTED_EDGE :
    LiouvilleApproximation selectedFactorialValue ↔
      EdgeSaturation actualReadout :=
  TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE.symm.trans
    (TPC_IFF_SHIFTED_EDGE_SATURATION
      actualReadout REGISTERED_ACTUAL_READOUT_EXACT)

theorem SHIFTED_EDGE_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE :
    EdgeSaturation actualReadout ↔
      BernsteinRadiusOne registeredHVRBernstein :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION
    actualReadout REGISTERED_ACTUAL_READOUT_EXACT).symm.trans
      TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE

theorem REGISTERED_BERNSTEIN_IFF_POSITIVE_HVR_EDGE :
    BernsteinRadiusOne registeredHVRBernstein ↔
      PositiveHVRMomentEdge registeredHVRResolvent :=
  TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE.symm.trans
    TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE

theorem REGISTERED_POSITIVE_HVR_IFF_PRINCIPAL_AHVR_TRACE :
    PositiveHVRMomentEdge registeredHVRResolvent ↔
      PrincipalAHVRTraceEdge registeredPrincipalAHVR :=
  TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE.symm.trans
    TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE

theorem REGISTERED_PRINCIPAL_AHVR_IFF_AHVRPNT_MOMENT_CLOSURE :
    PrincipalAHVRTraceEdge registeredPrincipalAHVR ↔
      PrincipalAHVRPNTMomentClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests :=
  TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE.symm.trans
    TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE

/-! ## Existing project axiom registry -/

/-- Data-level registry of the exact selected project endpoint objects. -/
structure RegisteredProjectAxiomBundle where
  qqrh : QQRHIdentification
  hxy : HXYEndpointPackage
  cayleyClosure : CayleyClosureEndpointPackage
  cayleyStructural : ATierGrandRHStructural.IdentityPackage
  dirichlet : ATierableDirichletGRHIdentities.IdentityPackage
  hvrBernstein : HVRBernsteinGrowth
  hvrResolvent : HVRPositiveResolvent
  principalAHVR : PrincipalAHVR
  principalAHVRPNT : PrincipalAHVRPNT

/-- No target proposition is added here; this is the exact native registry. -/
def REGISTERED_PROJECT_AXIOM_BUNDLE : RegisteredProjectAxiomBundle where
  qqrh := registeredQQRH
  hxy := registeredHXY
  cayleyClosure := registeredCayleyClosure
  cayleyStructural := registeredCayleyStructural
  dirichlet := registeredDirichletIdentities
  hvrBernstein := registeredHVRBernstein
  hvrResolvent := registeredHVRResolvent
  principalAHVR := registeredPrincipalAHVR
  principalAHVRPNT := registeredPrincipalAHVRPNT

/-- Proposition-level background supplied by already registered project
endpoints.  It is independent of every TPC object-identification conjecture. -/
structure RegisteredProjectBackground : Prop where
  nativeRH : _root_.RiemannHypothesis
  allSlopeQQRH : AllSlopeQQRH
  cofinalSlopeQQRH : CofinalSlopeQQRH
  allSlopePositivity : AllSlopePositivity registeredQQRH.angularProfile
  hxy : registeredHXY.hxy 1 1
  banach : registeredHXY.banachExt
  hilbert : registeredHXY.hilbertRep
  holomorphic : registeredHXY.holExt
  cayleyGolPhiZeroLoss : registeredCayleyClosure.golPhiZeroLoss
  cayleyZetaZeroLoss : registeredCayleyClosure.zetaZeroLoss
  cayleySaturation : registeredCayleyClosure.golPhiSaturation
  cayleyUnitEnergy : registeredCayleyClosure.golPhiUnitEnergyPreservation
  dedekindRH : DEDEKIND_RH endpointBatch.dedekindRH.family
  masterGrandRH : GRAND_RH_PLUS masterFamily
  masterPLSI : GlobalConservation masterPLSIAdapter
  masterExhaustion : AHVRPNTUniversalResolventExhaustion masterReadout
  masterFiniteArithmetic : FiniteArithmeticBound masterArithmeticData
  masterRamanujan : RAMANUJAN_GL masterBridge.satake
  masterGlobalLocal :
    GLOBAL_LOCAL_PLSI_CONSERVATION
      masterPLSIAdapter masterBridge.localAdapter
  masterAllAutomorphic : GRAND_RH_on masterBridge.arithmeticUniverse
  masterPrimeLaguerre : PrimeLaguerreIdentity masterArithmeticData
  bernsteinVariation :
    ∀ N : ℕ, registeredHVRBernstein.actualVariation N = 1
  bernsteinRootLimit :
    Tendsto registeredHVRBernstein.rootScale atTop
      (𝓝 registeredHVRBernstein.spectralRadius)
  positiveHVRSupport :
    registeredHVRResolvent.sigma (Set.Icc (0 : ℝ) 1) = 1
  positiveHVRMoments :
    ∀ n : ℕ,
      (∫ q : ℝ, q ^ n ∂registeredHVRResolvent.sigma) =
        registeredHVRResolvent.actualNormalizedMoment n
  positiveHVRGerm :
    registeredHVRResolvent.actualLogDerivative =ᶠ[𝓝 (0 : ℂ)]
      registeredHVRResolvent.resolvent
  principalAHVRSpectralMeasure :
    registeredPrincipalAHVR.spectralMeasure =
      registeredPrincipalAHVR.zeroMeasure
  principalAHVRReferenceSummable :
    Summable (fun n : ℕ => |registeredPrincipalAHVR.referenceTrace n|)
  principalAHVRDeterminant :
    ∀ z : ℂ,
      registeredPrincipalAHVR.determinant z =
        registeredPrincipalAHVR.amplitude z
  principalAHVRPNTReconstruction :
    ∀ f : TestFunction,
      Tendsto
        (fun X : ℕ => registeredPrincipalAHVRPNT.primeStatistic X f)
        atTop (𝓝 (registeredPrincipalAHVRPNT.zeroStatistic f))
  principalAHVRPNTPositivity :
    ∀ f : TestFunction, (∀ t : ℝ, 0 ≤ f t) →
      0 ≤ registeredPrincipalAHVRPNT.zeroStatistic f
  movingAbelTarget :
    AHVRPNTOnlyAxiomAssembly.MovingAbelTarget
  eventualFixedTail :
    AHVRPNTFixedTailEventualClosure.EventualFixedAbscissaTailControl
      principalCharacter

theorem REGISTERED_PROJECT_BACKGROUND : RegisteredProjectBackground := by
  have hRH : _root_.RiemannHypothesis :=
    PRINCIPAL_STRIP_RH_IFF_NATIVE_RIEMANN_HYPOTHESIS.mp
      REGISTERED_PRINCIPAL_STRIP_RH
  have hHXY := REGISTERED_NATIVE_FUNCTION_SPACE_CLOSURE 1 1
  exact
    { nativeRH := hRH
      allSlopeQQRH := registeredQQRH.allSlope
      cofinalSlopeQQRH := registeredQQRH.cofinalSlope
      allSlopePositivity := registeredQQRH.allSlopePositivity
      hxy := hHXY.1
      banach := hHXY.2.1
      hilbert := hHXY.2.2.1
      holomorphic := hHXY.2.2.2
      cayleyGolPhiZeroLoss :=
        registeredCayleyClosure.equivalences.1.mpr hRH
      cayleyZetaZeroLoss :=
        registeredCayleyClosure.equivalences.2.1.mpr hRH
      cayleySaturation :=
        registeredCayleyClosure.equivalences.2.2.1.mpr hRH
      cayleyUnitEnergy :=
        registeredCayleyClosure.equivalences.2.2.2.mpr hRH
      dedekindRH := A_TIERABLE_DEDEKIND_RH_ENDPOINT
      masterGrandRH := REGISTERED_MASTER_GRAND_RH
      masterPLSI := masterFormalProperties.globalConservation
      masterExhaustion := masterFormalProperties.ahvrpntExhaustion
      masterFiniteArithmetic := masterFormalProperties.finiteArithmeticBound
      masterRamanujan := masterFormalProperties.ramanujan
      masterGlobalLocal := masterFormalProperties.globalLocalConservation
      masterAllAutomorphic := masterFormalProperties.allAutomorphicGrandRH
      masterPrimeLaguerre := masterFormalProperties.primeLaguerreIdentity
      bernsteinVariation := registeredHVRBernstein.variation_one
      bernsteinRootLimit := registeredHVRBernstein.rootScale_tendsto
      positiveHVRSupport := registeredHVRResolvent.support_on_unit_interval
      positiveHVRMoments := registeredHVRResolvent.moments
      positiveHVRGerm := registeredHVRResolvent.germ
      principalAHVRSpectralMeasure :=
        registeredPrincipalAHVR.exactSpectralMeasure
      principalAHVRReferenceSummable :=
        registeredPrincipalAHVR.referenceSummable
      principalAHVRDeterminant := registeredPrincipalAHVR.determinantIdentity
      principalAHVRPNTReconstruction :=
        registeredPrincipalAHVRPNT.reconstruction
      principalAHVRPNTPositivity :=
        registeredPrincipalAHVRPNT.positiveZeroStatistic
      movingAbelTarget := AHVRPNTMovingAbelClosure.MOVING_ABEL_TARGET_NATIVE
      eventualFixedTail :=
        AHVRPNTFixedTailEventualClosure.nativeEventualFixedAbscissaTailControl
          principalCharacter }

/-- The theoremic eventual fixed-tail provider closes the fixed-abscissa
Cauchy receiver from its still-explicit subpolynomial cancellation input. -/
theorem REGISTERED_FIXED_TAIL_TO_CAUCHY
    (h : SubpolynomialCancellation principalCharacter) :
    FixedAbscissaCauchy principalCharacter :=
  AHVRPNTFixedTailEventualClosure.
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE principalCharacter h

/-- Selected edges from the complete Dirichlet identity atlas.  The
RH-to-primitive-GRH implication remains only the frontier proposition shown. -/
theorem REGISTERED_DIRICHLET_PRIMITIVE_IFF_TEXTBOOK :
    registeredDirichletClosure.primitiveGRH ↔
      registeredDirichletClosure.textbookGRH :=
  registeredDirichletClosure.primitiveGRH_iff_textbookGRH

theorem REGISTERED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_PRIMITIVE :
    registeredDirichletClosure.generalizedDirichletCayleyZeroLoss ↔
      registeredDirichletClosure.primitiveGRH :=
  registeredDirichletClosure.cayleyZeroLoss_iff_primitiveGRH

theorem REGISTERED_DIRICHLET_FOUR_FACTOR_FRONTIER :
    registeredDirichletFrontier.fourCompletedLFactorsNonzero ↔
      (_root_.RiemannHypothesis →
        registeredDirichletClosure.primitiveGRH) :=
  registeredDirichletFrontier.fourFactors_iff_rh_implies_primitiveGRH

theorem REGISTERED_DIRICHLET_HVR_PROPAGATION :
    registeredDirichletHVR.relativePropagationFromBase ↔
      registeredDirichletHVR.globalPropagationFromBase :=
  registeredDirichletHVR.relativePropagation_iff_globalPropagation

/-! ## Exact PLSI Fourier-frontier attachments -/

theorem REGISTERED_MASTER_WEIGHTED_L1 :
    AutomorphicWeightedL1 masterArithmeticData :=
  registeredFourierCore.weightedL1IffGrand.mpr REGISTERED_MASTER_GRAND_RH

theorem REGISTERED_MASTER_WEIGHTED_L2 :
    AutomorphicWeightedL2 masterArithmeticData :=
  registeredFourierCore.weightedL2IffGrand.mpr REGISTERED_MASTER_GRAND_RH

theorem REGISTERED_MASTER_POSITIVE_TOEPLITZ :
    AutomorphicPositiveToeplitz masterArithmeticData :=
  registeredFourierCore.positiveToeplitzIffGrand.mpr REGISTERED_MASTER_GRAND_RH

theorem REGISTERED_MASTER_HVR_TRANSFER :
    AutomorphicHVRTransfer masterArithmeticData registeredHVRBernstein :=
  registeredFourierCore.registeredHVRIffGrand.mpr REGISTERED_MASTER_GRAND_RH

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_WEIGHTED_L1
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ AutomorphicWeightedL1 masterArithmeticData :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    registeredFourierCore.weightedL1IffGrand.symm

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_WEIGHTED_L2
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ AutomorphicWeightedL2 masterArithmeticData :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    registeredFourierCore.weightedL2IffGrand.symm

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_POSITIVE_TOEPLITZ
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧
        AutomorphicPositiveToeplitz masterArithmeticData :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    registeredFourierCore.positiveToeplitzIffGrand.symm

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_HVR_TRANSFER
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧
        AutomorphicHVRTransfer masterArithmeticData registeredHVRBernstein :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    registeredFourierCore.registeredHVRIffGrand.symm

/-! Ramanujan remains conditional on an explicit completeness interface. -/

theorem JOINT_CERTIFICATE_IFF_TPC_AND_RAMANUJAN_OF_RADIAL_COMPLETENESS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (C : SatakeRadialCompleteness masterFamily masterBridge.satake) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ RAMANUJAN_GL masterBridge.satake :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS
      masterBridge C)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_RAMANUJAN_OF_BALANCED_COMPLETENESS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (C : SatakeBalancedMomentCompleteness
      masterFamily masterBridge.satake) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ RAMANUJAN_GL masterBridge.satake :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS
      masterBridge C)

/-! ## Equivalence atlas and asserted network -/

structure RegisteredNativeAnalyticEquivalenceAtlas : Prop where
  tpcIffLiouville :
    TwinPrimeConjecture ↔ LiouvilleApproximation selectedFactorialValue
  liouvilleIffShiftedEdge :
    LiouvilleApproximation selectedFactorialValue ↔
      EdgeSaturation actualReadout
  shiftedEdgeIffBernstein :
    EdgeSaturation actualReadout ↔
      BernsteinRadiusOne registeredHVRBernstein
  bernsteinIffPositiveHVR :
    BernsteinRadiusOne registeredHVRBernstein ↔
      PositiveHVRMomentEdge registeredHVRResolvent
  positiveHVRIffPrincipalAHVR :
    PositiveHVRMomentEdge registeredHVRResolvent ↔
      PrincipalAHVRTraceEdge registeredPrincipalAHVR
  principalAHVRIffAHVRPNT :
    PrincipalAHVRTraceEdge registeredPrincipalAHVR ↔
      PrincipalAHVRPNTMomentClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests
  tpcIffProjectionNetwork :
    TwinPrimeConjecture ↔
      ProjectionAdmitted.RegisteredProjectionClosureNetwork
  tpcIffMasterJoint :
    TwinPrimeConjecture ↔
      JointProjectCertificate actualReadout masterFamily

theorem REGISTERED_NATIVE_ANALYTIC_EQUIVALENCE_ATLAS :
    RegisteredNativeAnalyticEquivalenceAtlas where
  tpcIffLiouville := TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE
  liouvilleIffShiftedEdge :=
    SELECTED_FACTORIAL_LIOUVILLE_IFF_SHIFTED_EDGE
  shiftedEdgeIffBernstein :=
    SHIFTED_EDGE_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE
  bernsteinIffPositiveHVR :=
    REGISTERED_BERNSTEIN_IFF_POSITIVE_HVR_EDGE
  positiveHVRIffPrincipalAHVR :=
    REGISTERED_POSITIVE_HVR_IFF_PRINCIPAL_AHVR_TRACE
  principalAHVRIffAHVRPNT :=
    REGISTERED_PRINCIPAL_AHVR_IFF_AHVRPNT_MOMENT_CLOSURE
  tpcIffProjectionNetwork :=
    ProjectionAdmitted.TPC_IFF_REGISTERED_PROJECTION_NETWORK
  tpcIffMasterJoint :=
    TPC_IFF_REGISTERED_MASTER_JOINT
      actualReadout REGISTERED_ACTUAL_READOUT_EXACT

structure RegisteredNativeAnalyticClosureNetwork : Prop where
  background : RegisteredProjectBackground
  factorialLiouville : LiouvilleApproximation selectedFactorialValue
  shiftedEdge : EdgeSaturation actualReadout
  bernsteinRadiusOne : BernsteinRadiusOne registeredHVRBernstein
  positiveHVRMomentEdge : PositiveHVRMomentEdge registeredHVRResolvent
  principalAHVRTraceEdge : PrincipalAHVRTraceEdge registeredPrincipalAHVR
  principalAHVRPNTMomentClosure :
    PrincipalAHVRPNTMomentClosure
      registeredPrincipalAHVRPNT registeredAHVRPNTTests
  projection : ProjectionAdmitted.RegisteredProjectionClosureNetwork
  masterJoint : JointProjectCertificate actualReadout masterFamily
  masterWeightedL1 : AutomorphicWeightedL1 masterArithmeticData
  masterWeightedL2 : AutomorphicWeightedL2 masterArithmeticData
  masterPositiveToeplitz : AutomorphicPositiveToeplitz masterArithmeticData
  masterHVRTransfer :
    AutomorphicHVRTransfer masterArithmeticData registeredHVRBernstein
  twinPrimes : TwinPrimeConjecture

theorem NATIVE_ANALYTIC_NETWORK_IFF_TPC :
    RegisteredNativeAnalyticClosureNetwork ↔ TwinPrimeConjecture := by
  constructor
  · exact fun h => h.twinPrimes
  · intro hTPC
    exact
      { background := REGISTERED_PROJECT_BACKGROUND
        factorialLiouville := TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE.mp hTPC
        shiftedEdge :=
          (TPC_IFF_SHIFTED_EDGE_SATURATION
            actualReadout REGISTERED_ACTUAL_READOUT_EXACT).mp hTPC
        bernsteinRadiusOne :=
          TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE.mp hTPC
        positiveHVRMomentEdge :=
          TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE.mp hTPC
        principalAHVRTraceEdge :=
          TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE.mp hTPC
        principalAHVRPNTMomentClosure :=
          TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE.mp hTPC
        projection :=
          ProjectionAdmitted.TPC_IFF_REGISTERED_PROJECTION_NETWORK.mp hTPC
        masterJoint :=
          (TPC_IFF_REGISTERED_MASTER_JOINT
            actualReadout REGISTERED_ACTUAL_READOUT_EXACT).mp hTPC
        masterWeightedL1 := REGISTERED_MASTER_WEIGHTED_L1
        masterWeightedL2 := REGISTERED_MASTER_WEIGHTED_L2
        masterPositiveToeplitz := REGISTERED_MASTER_POSITIVE_TOEPLITZ
        masterHVRTransfer := REGISTERED_MASTER_HVR_TRANSFER
        twinPrimes := hTPC }

theorem TPC_IFF_REGISTERED_NATIVE_ANALYTIC_NETWORK :
    TwinPrimeConjecture ↔ RegisteredNativeAnalyticClosureNetwork :=
  NATIVE_ANALYTIC_NETWORK_IFF_TPC.symm

/-- First assertion of the assembled network.  It reuses the already registered
shifted-Weil-margin route; it does not arise from object matching. -/
theorem REGISTERED_NATIVE_ANALYTIC_CLOSURE_NETWORK :
    RegisteredNativeAnalyticClosureNetwork :=
  NATIVE_ANALYTIC_NETWORK_IFF_TPC.mpr REGISTERED_TPC_FROM_ORDERED_WEIL

#print axioms TPC_IFF_FACTORIAL_MODEL_LIOUVILLE
#print axioms EDGE_SATURATION_IFF_BERNSTEIN_RADIUS_ONE
#print axioms TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE
#print axioms TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE
#print axioms TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE
#print axioms TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE
#print axioms REGISTERED_PROJECT_BACKGROUND
#print axioms JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_WEIGHTED_L2
#print axioms REGISTERED_NATIVE_ANALYTIC_EQUIVALENCE_ATLAS
#print axioms TPC_IFF_REGISTERED_NATIVE_ANALYTIC_NETWORK
#print axioms REGISTERED_NATIVE_ANALYTIC_CLOSURE_NETWORK

end AttackOnTPC.ConjecturalClosure.NativeEndpointAdmitted
