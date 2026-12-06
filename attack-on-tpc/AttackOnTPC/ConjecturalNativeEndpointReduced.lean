import AttackOnTPC.ConjecturalNativeEndpointEdges
import AttackOnTPC.ConjecturalClosureLanglands
import AttackOnTPC.UnifiedTraceAdmitted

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
open LanglandsAssembly.PLSIAxiomatic
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.ConjecturalClosure

namespace AttackOnTPC.ConjecturalClosure.NativeEndpointReduced

/-!
# Reduced native-endpoint TPC closure

This target deliberately avoids the unrelated replacement-spine, Weil-kernel,
completed-L and extended Fourier-frontier modules. It uses only the native
endpoint registry, the already selected exact master package, the proved TPC
Hausdorff-moment equivalence, and the explicit unified-certificate TPC
admission. The four scalar object identifications and the factorial Liouville
bridge remain visible conjectural inputs.
-/

axiom AX_TWIN_PRIME_FACTORIAL_ANALYTIC_MODEL :
  TwinPrimeFactorialAnalyticModel

abbrev selectedFactorialValue : ℝ := twinPrimeFactorialValue

abbrev registeredHVRBernstein : HVRBernsteinGrowth :=
  A_TIERABLE_HVR_BERNSTEIN_ENDPOINT

abbrev registeredHVRResolvent : HVRPositiveResolvent :=
  A_TIERABLE_HVR_RESOLVENT_ENDPOINT

abbrev registeredPrincipalAHVR : PrincipalAHVR :=
  A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT

abbrev registeredPrincipalAHVRPNT : PrincipalAHVRPNT :=
  A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

abbrev registeredQQRH : QQRHIdentification :=
  A_TIERABLE_QQRH_ENDPOINT

abbrev registeredHXY : HXYEndpointPackage :=
  A_TIERABLE_HXY_ENDPOINT

abbrev registeredCayleyClosure : CayleyClosureEndpointPackage :=
  A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT

abbrev registeredDirichletIdentities :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT

abbrev registeredDirichletClosure :
    ATierableDirichletGRHIdentities.ClosureIdentityPackage :=
  registeredDirichletIdentities.closure

/-- The four object-matching conjectures contain only equalities of already
selected scalar sequences. No field asserts TPC or an edge witness. -/
axiom AX_TPC_BERNSTEIN_MOMENT_IDENTIFICATION :
  BernsteinMomentIdentification canonicalReadout registeredHVRBernstein

axiom AX_TPC_POSITIVE_HVR_MOMENT_IDENTIFICATION :
  PositiveHVRMomentIdentification canonicalReadout registeredHVRResolvent

axiom AX_TPC_PRINCIPAL_AHVR_TRACE_IDENTIFICATION :
  PrincipalAHVRTraceIdentification canonicalReadout registeredPrincipalAHVR

axiom AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION :
  PrincipalAHVRPNTZeroIdentification canonicalReadout registeredPrincipalAHVRPNT

abbrev registeredAHVRPNTTests : ℕ → LanglandsAssembly.TestFunction :=
  AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION.tests

/-! ## Consecutive analytic equivalences -/

theorem TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE :
    TwinPrimeConjecture ↔ LiouvilleApproximation selectedFactorialValue :=
  TPC_IFF_FACTORIAL_MODEL_LIOUVILLE
    AX_TWIN_PRIME_FACTORIAL_ANALYTIC_MODEL

theorem TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE :
    TwinPrimeConjecture ↔ BernsteinRadiusOne registeredHVRBernstein :=
  TPC_IFF_BERNSTEIN_RADIUS_ONE canonicalReadout canonicalReadout_exact
    registeredHVRBernstein AX_TPC_BERNSTEIN_MOMENT_IDENTIFICATION

theorem TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE :
    TwinPrimeConjecture ↔ PositiveHVRMomentEdge registeredHVRResolvent :=
  TPC_IFF_POSITIVE_HVR_MOMENT_EDGE canonicalReadout canonicalReadout_exact
    registeredHVRResolvent AX_TPC_POSITIVE_HVR_MOMENT_IDENTIFICATION

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE :
    TwinPrimeConjecture ↔ PrincipalAHVRTraceEdge registeredPrincipalAHVR :=
  TPC_IFF_PRINCIPAL_AHVR_TRACE_EDGE canonicalReadout canonicalReadout_exact
    registeredPrincipalAHVR AX_TPC_PRINCIPAL_AHVR_TRACE_IDENTIFICATION

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE :
    TwinPrimeConjecture ↔
      PrincipalAHVRPNTMomentClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests :=
  TPC_IFF_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE
    canonicalReadout canonicalReadout_exact registeredPrincipalAHVRPNT
    AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION

theorem SELECTED_FACTORIAL_LIOUVILLE_IFF_SHIFTED_EDGE :
    LiouvilleApproximation selectedFactorialValue ↔
      EdgeSaturation canonicalReadout :=
  TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE.symm.trans
    (TPC_IFF_SHIFTED_EDGE_SATURATION
      canonicalReadout canonicalReadout_exact)

theorem SHIFTED_EDGE_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE :
    EdgeSaturation canonicalReadout ↔
      BernsteinRadiusOne registeredHVRBernstein :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION
    canonicalReadout canonicalReadout_exact).symm.trans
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

/-! ## Full endpoint closures -/

structure BernsteinFullClosure (B : HVRBernsteinGrowth) : Prop where
  radiusOne : BernsteinRadiusOne B
  variationOne : ∀ N : ℕ, B.actualVariation N = 1
  rootLimit : Tendsto B.rootScale atTop (𝓝 B.spectralRadius)

structure PositiveHVRFullClosure (H : HVRPositiveResolvent) : Prop where
  edge : PositiveHVRMomentEdge H
  probability : IsProbabilityMeasure H.sigma
  support : H.sigma (Set.Icc (0 : ℝ) 1) = 1
  moments :
    ∀ n : ℕ, (∫ q : ℝ, q ^ n ∂H.sigma) = H.actualNormalizedMoment n
  germ : H.actualLogDerivative =ᶠ[𝓝 (0 : ℂ)] H.resolvent
  upperHalfPlane :
    ∀ z : ℂ, 0 < z.im → H.actualLogDerivative z = H.resolvent z

structure PrincipalAHVRFullClosure (H : PrincipalAHVR) : Prop where
  edge : PrincipalAHVRTraceEdge H
  selfAdjoint : H.selfAdjointPredicate H.operator
  spectralMeasure : H.spectralMeasure = H.zeroMeasure
  traceSummable : Summable (fun n : ℕ => |H.referenceTrace n|)
  determinant : ∀ z : ℂ, H.determinant z = H.amplitude z
  scalarODE :
    ∀ a : ℝ, 0 < a →
      H.responseDerivative a = H.hilbertSchmidtColumnNormSq a * H.response a

structure PrincipalAHVRPNTFullClosure
    (P : PrincipalAHVRPNT)
    (tests : ℕ → LanglandsAssembly.TestFunction) : Prop where
  momentClosure : PrincipalAHVRPNTMomentClosure P tests
  positiveZeroStatistic :
    ∀ f : LanglandsAssembly.TestFunction,
      (∀ t : ℝ, 0 ≤ f t) → 0 ≤ P.zeroStatistic f

theorem TPC_IFF_REGISTERED_BERNSTEIN_FULL_CLOSURE :
    TwinPrimeConjecture ↔ BernsteinFullClosure registeredHVRBernstein := by
  constructor
  · intro hTPC
    exact
      { radiusOne := TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE.mp hTPC
        variationOne := registeredHVRBernstein.variation_one
        rootLimit := registeredHVRBernstein.rootScale_tendsto }
  · intro h
    exact TPC_IFF_REGISTERED_BERNSTEIN_RADIUS_ONE.mpr h.radiusOne

theorem TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE :
    TwinPrimeConjecture ↔ PositiveHVRFullClosure registeredHVRResolvent := by
  constructor
  · intro hTPC
    exact
      { edge := TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE.mp hTPC
        probability := registeredHVRResolvent.probability
        support := registeredHVRResolvent.support_on_unit_interval
        moments := registeredHVRResolvent.moments
        germ := registeredHVRResolvent.germ
        upperHalfPlane := registeredHVRResolvent.upperHalfPlane }
  · intro h
    exact TPC_IFF_REGISTERED_POSITIVE_HVR_MOMENT_EDGE.mpr h.edge

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE :
    TwinPrimeConjecture ↔ PrincipalAHVRFullClosure registeredPrincipalAHVR := by
  constructor
  · intro hTPC
    exact
      { edge := TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE.mp hTPC
        selfAdjoint := registeredPrincipalAHVR.selfAdjoint
        spectralMeasure := registeredPrincipalAHVR.exactSpectralMeasure
        traceSummable := registeredPrincipalAHVR.referenceSummable
        determinant := registeredPrincipalAHVR.determinantIdentity
        scalarODE := registeredPrincipalAHVR.scalarODE }
  · intro h
    exact TPC_IFF_REGISTERED_PRINCIPAL_AHVR_TRACE_EDGE.mpr h.edge

theorem TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_FULL_CLOSURE :
    TwinPrimeConjecture ↔
      PrincipalAHVRPNTFullClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests := by
  constructor
  · intro hTPC
    exact
      { momentClosure :=
          TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE.mp hTPC
        positiveZeroStatistic :=
          registeredPrincipalAHVRPNT.positiveZeroStatistic }
  · intro h
    exact
      TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE.mpr
        h.momentClosure

theorem REGISTERED_BERNSTEIN_FULL_IFF_POSITIVE_HVR_FULL :
    BernsteinFullClosure registeredHVRBernstein ↔
      PositiveHVRFullClosure registeredHVRResolvent :=
  TPC_IFF_REGISTERED_BERNSTEIN_FULL_CLOSURE.symm.trans
    TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE

theorem REGISTERED_POSITIVE_HVR_FULL_IFF_PRINCIPAL_AHVR_FULL :
    PositiveHVRFullClosure registeredHVRResolvent ↔
      PrincipalAHVRFullClosure registeredPrincipalAHVR :=
  TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE.symm.trans
    TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE

theorem REGISTERED_PRINCIPAL_AHVR_FULL_IFF_AHVRPNT_FULL :
    PrincipalAHVRFullClosure registeredPrincipalAHVR ↔
      PrincipalAHVRPNTFullClosure
        registeredPrincipalAHVRPNT registeredAHVRPNTTests :=
  TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE.symm.trans
    TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_FULL_CLOSURE

/-! ## Existing project background carried beside TPC -/

structure RegisteredReducedProjectBackground : Prop where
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
    GLOBAL_LOCAL_PLSI_CONSERVATION masterPLSIAdapter masterBridge.localAdapter
  masterAllAutomorphic : GRAND_RH_on masterBridge.arithmeticUniverse
  masterPrimeLaguerre : PrimeLaguerreIdentity masterArithmeticData

theorem REGISTERED_REDUCED_PROJECT_BACKGROUND :
    RegisteredReducedProjectBackground := by
  have hRH : _root_.RiemannHypothesis :=
    registeredQQRH.rh_iff_allSlope.mpr registeredQQRH.allSlope
  exact
    { nativeRH := hRH
      allSlopeQQRH := registeredQQRH.allSlope
      cofinalSlopeQQRH := registeredQQRH.cofinalSlope
      allSlopePositivity := registeredQQRH.allSlopePositivity
      hxy := (registeredHXY.equivalences.1 1 1).mpr hRH
      banach := registeredHXY.equivalences.2.1.mp hRH
      hilbert := registeredHXY.equivalences.2.2.1.mp hRH
      holomorphic := registeredHXY.equivalences.2.2.2.mp hRH
      cayleyGolPhiZeroLoss := registeredCayleyClosure.equivalences.1.mpr hRH
      cayleyZetaZeroLoss := registeredCayleyClosure.equivalences.2.1.mpr hRH
      cayleySaturation := registeredCayleyClosure.equivalences.2.2.1.mpr hRH
      cayleyUnitEnergy := registeredCayleyClosure.equivalences.2.2.2.mpr hRH
      dedekindRH := A_TIERABLE_DEDEKIND_RH_ENDPOINT
      masterGrandRH := REGISTERED_MASTER_GRAND_RH
      masterPLSI := masterFormalProperties.globalConservation
      masterExhaustion := masterFormalProperties.ahvrpntExhaustion
      masterFiniteArithmetic := masterFormalProperties.finiteArithmeticBound
      masterRamanujan := masterFormalProperties.ramanujan
      masterGlobalLocal := masterFormalProperties.globalLocalConservation
      masterAllAutomorphic := masterFormalProperties.allAutomorphicGrandRH
      masterPrimeLaguerre := masterFormalProperties.primeLaguerreIdentity }

/-- Honest product attachment: the project node remains independent of TPC. -/
def WithTPC (P : Prop) : Prop := TwinPrimeConjecture ∧ P

theorem TPC_IFF_WITH_REGISTERED_PROJECT_NODE
    (P : Prop) (hP : P) : TwinPrimeConjecture ↔ WithTPC P := by
  constructor
  · intro hTPC
    exact ⟨hTPC, hP⟩
  · intro h
    exact h.1

theorem TPC_IFF_WITH_NATIVE_RH :
    TwinPrimeConjecture ↔ WithTPC _root_.RiemannHypothesis :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.nativeRH

theorem TPC_IFF_WITH_NATIVE_ALL_SLOPE_QQRH :
    TwinPrimeConjecture ↔ WithTPC AllSlopeQQRH :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.allSlopeQQRH

theorem TPC_IFF_WITH_NATIVE_HXY :
    TwinPrimeConjecture ↔ WithTPC (registeredHXY.hxy 1 1) :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.hxy

theorem TPC_IFF_WITH_NATIVE_HILBERT_REPRESENTATION :
    TwinPrimeConjecture ↔ WithTPC registeredHXY.hilbertRep :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.hilbert

theorem TPC_IFF_WITH_NATIVE_CAYLEY_ZERO_LOSS :
    TwinPrimeConjecture ↔ WithTPC registeredCayleyClosure.golPhiZeroLoss :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.cayleyGolPhiZeroLoss

theorem TPC_IFF_WITH_SELECTED_DEDEKIND_RH :
    TwinPrimeConjecture ↔
      WithTPC (DEDEKIND_RH endpointBatch.dedekindRH.family) :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.dedekindRH

theorem TPC_IFF_WITH_MASTER_GLOBAL_PLSI :
    TwinPrimeConjecture ↔ WithTPC (GlobalConservation masterPLSIAdapter) :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.masterPLSI

theorem TPC_IFF_WITH_MASTER_AHVRPNT_EXHAUSTION :
    TwinPrimeConjecture ↔
      WithTPC (AHVRPNTUniversalResolventExhaustion masterReadout) :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.masterExhaustion

theorem TPC_IFF_WITH_MASTER_RAMANUJAN :
    TwinPrimeConjecture ↔ WithTPC (RAMANUJAN_GL masterBridge.satake) :=
  TPC_IFF_WITH_REGISTERED_PROJECT_NODE _
    REGISTERED_REDUCED_PROJECT_BACKGROUND.masterRamanujan

/-! ## Dirichlet identity subchain, without a primitive-GRH inhabitant -/

def TPCDirichletPrimitiveClosure : Prop :=
  TwinPrimeConjecture ∧ registeredDirichletClosure.primitiveGRH

def TPCDirichletTextbookClosure : Prop :=
  TwinPrimeConjecture ∧ registeredDirichletClosure.textbookGRH

def TPCDirichletCayleyClosure : Prop :=
  TwinPrimeConjecture ∧
    registeredDirichletClosure.generalizedDirichletCayleyZeroLoss

theorem TPC_DIRICHLET_PRIMITIVE_IFF_TEXTBOOK :
    TPCDirichletPrimitiveClosure ↔ TPCDirichletTextbookClosure :=
  and_congr Iff.rfl registeredDirichletClosure.primitiveGRH_iff_textbookGRH

theorem TPC_DIRICHLET_TEXTBOOK_IFF_CAYLEY :
    TPCDirichletTextbookClosure ↔ TPCDirichletCayleyClosure :=
  and_congr Iff.rfl
    (registeredDirichletClosure.primitiveGRH_iff_textbookGRH.symm.trans
      registeredDirichletClosure.cayleyZeroLoss_iff_primitiveGRH.symm)

/-! ## Capstone network, supplied by the existing unified TPC admission -/

structure RegisteredReducedNativeAnalyticClosureNetwork : Prop where
  closureChain : ClosureChain canonicalReadout
  tpc : TwinPrimeConjecture
  factorialLiouville : LiouvilleApproximation selectedFactorialValue
  factorialIrrational : Irrational selectedFactorialValue
  factorialTranscendental : Transcendental ℤ selectedFactorialValue
  bernsteinFull : BernsteinFullClosure registeredHVRBernstein
  positiveHVRFull : PositiveHVRFullClosure registeredHVRResolvent
  principalAHVRFull : PrincipalAHVRFullClosure registeredPrincipalAHVR
  principalAHVRPNTFull :
    PrincipalAHVRPNTFullClosure
      registeredPrincipalAHVRPNT registeredAHVRPNTTests
  projectBackground : RegisteredReducedProjectBackground
  masterJoint : JointProjectCertificate canonicalReadout masterFamily
  arithmeticGGH : GGHTailSaturation
  arithmeticGP : GPTailFloor

theorem REGISTERED_REDUCED_NATIVE_ANALYTIC_CLOSURE_NETWORK :
    RegisteredReducedNativeAnalyticClosureNetwork := by
  have hTPC : TwinPrimeConjecture :=
    AttackOnTPC.UnifiedTrace.Admitted.AXIOMATIC_UNIFIED_TPC
  have hLiouville := TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE.mp hTPC
  exact
    { closureChain := CANONICAL_CLOSURE_CHAIN
      tpc := hTPC
      factorialLiouville := hLiouville
      factorialIrrational := Liouville.irrational hLiouville
      factorialTranscendental := Liouville.transcendental hLiouville
      bernsteinFull := TPC_IFF_REGISTERED_BERNSTEIN_FULL_CLOSURE.mp hTPC
      positiveHVRFull :=
        TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE.mp hTPC
      principalAHVRFull :=
        TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE.mp hTPC
      principalAHVRPNTFull :=
        TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_FULL_CLOSURE.mp hTPC
      projectBackground := REGISTERED_REDUCED_PROJECT_BACKGROUND
      masterJoint := TPC_IFF_CANONICAL_MASTER_JOINT.mp hTPC
      arithmeticGGH := TPC_IFF_GGH_TAIL_SATURATION.mp hTPC
      arithmeticGP := TPC_IFF_GP_TAIL_FLOOR.mp hTPC }

theorem TPC_IFF_REGISTERED_REDUCED_NATIVE_ANALYTIC_NETWORK :
    TwinPrimeConjecture ↔ RegisteredReducedNativeAnalyticClosureNetwork := by
  constructor
  · intro hTPC
    have hLiouville := TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE.mp hTPC
    exact
      { closureChain := CANONICAL_CLOSURE_CHAIN
        tpc := hTPC
        factorialLiouville := hLiouville
        factorialIrrational := Liouville.irrational hLiouville
        factorialTranscendental := Liouville.transcendental hLiouville
        bernsteinFull := TPC_IFF_REGISTERED_BERNSTEIN_FULL_CLOSURE.mp hTPC
        positiveHVRFull :=
          TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE.mp hTPC
        principalAHVRFull :=
          TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE.mp hTPC
        principalAHVRPNTFull :=
          TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_FULL_CLOSURE.mp hTPC
        projectBackground := REGISTERED_REDUCED_PROJECT_BACKGROUND
        masterJoint := TPC_IFF_CANONICAL_MASTER_JOINT.mp hTPC
        arithmeticGGH := TPC_IFF_GGH_TAIL_SATURATION.mp hTPC
        arithmeticGP := TPC_IFF_GP_TAIL_FLOOR.mp hTPC }
  · intro h
    exact h.tpc

#print axioms TPC_IFF_SELECTED_FACTORIAL_LIOUVILLE
#print axioms TPC_IFF_REGISTERED_BERNSTEIN_FULL_CLOSURE
#print axioms TPC_IFF_REGISTERED_POSITIVE_HVR_FULL_CLOSURE
#print axioms TPC_IFF_REGISTERED_PRINCIPAL_AHVR_FULL_CLOSURE
#print axioms TPC_IFF_REGISTERED_PRINCIPAL_AHVRPNT_FULL_CLOSURE
#print axioms REGISTERED_REDUCED_PROJECT_BACKGROUND
#print axioms REGISTERED_REDUCED_NATIVE_ANALYTIC_CLOSURE_NETWORK
#print axioms TPC_IFF_REGISTERED_REDUCED_NATIVE_ANALYTIC_NETWORK

end AttackOnTPC.ConjecturalClosure.NativeEndpointReduced