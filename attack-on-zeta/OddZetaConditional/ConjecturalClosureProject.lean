import OddZetaConditional.ConjecturalClosureCore
import OddZetaConditional.UniformAdjacentQQRHObstruction
import LanglandsAssembly.ATierHXY
import LanglandsAssembly.ATierCayley
import LanglandsAssembly.DirichletDedekindGrandRHChain
import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.SoftATierExactPLSIMasterClosure

/-!
# Explicit conjectural closure through the actual project endpoints

The canonical arithmetic anchor is unchanged. The two new OPEN bridge
propositions below concern literal integer certificates and literal zeta-zero
cones. They are arguments, not axioms or proved research claims.

The existing HXY, Cayley and Dirichlet identity packages retain their external
axiom dependencies. Actual PLSI, AHVRPNT and arithmetic receivers retain all
their providers. The selected master-data builder reuses the already existing
ExactMasterBridgePackage; it does not invent a replacement family.

No new research axiom or omitted proof is declared here. PREPARED_SOURCE:
static preparation only; matching native work evidence is separate.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjecturalClosureProject

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment UniformAdjacentQQRHObstruction
open ConjecturalClosureCore
open LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.PLSIAxiomatic

/-- OPEN forward arithmetic bridge: native all-slope QQRH controls the
literal integer cross-numerators and reduced previous denominators. -/
def QQRHPrimitiveContentBridge : Prop :=
  AllSlopeQQRH →
    ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ,
      CrossCheck (OddZetaEulerHankel.hankelRoot k) B J n

/-- OPEN reverse matching bridge: admission makes every actual zeta zero
belong to every integer cone of the fixed seventh-zeta benchmark. -/
def CanonicalZeroConeBridge : Prop :=
  CONJECTURE_ZETA_ODD → ∀ J n : ℕ,
    NativeZeroIntegerCone Zeta7EulerHankel.hankelRoot J n

/-- An already supplied actual all-slope QQRH endpoint fills the matching
bridge directly. No additional zero-cone research axiom is needed. -/
theorem NATIVE_ZERO_CONE_BRIDGE_OF_ALL_SLOPE_QQRH
    (h : AllSlopeQQRH) : CanonicalZeroConeBridge := by
  intro _ J n
  have hcost := Zeta7QQRHAttachment.ZETA7_ARITHMETIC_COST_POS J n
  exact (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
    Zeta7EulerHankel.hankelRoot J n hcost).mp
      (h (arithmeticSlope Zeta7EulerHankel.hankelRoot J n)
        (arithmeticSlope_pos Zeta7EulerHankel.hankelRoot J n hcost))

theorem CZO_IFF_ALL_SLOPE_QQRH
    (hcontent : QQRHPrimitiveContentBridge)
    (hcones : CanonicalZeroConeBridge) :
    CONJECTURE_ZETA_ODD ↔ AllSlopeQQRH := by
  constructor
  · intro h
    apply ConjectureZetaOddConsequences.ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD_AND_ZETA7_SAMPLING h
    intro J n
    exact (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
      Zeta7EulerHankel.hankelRoot J n
      (Zeta7QQRHAttachment.ZETA7_ARITHMETIC_COST_POS J n)).mpr
        (hcones h J n)
  · intro h
    apply ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mpr
    exact hcontent h

/-- The native identification is kept separate from the two research gaps.
The registered QQRH endpoint can supply rhIffQQRH, but cannot supply either
new arithmetic bridge merely by having an allSlope field. -/
structure NativeClosureData : Prop where
  primitiveContent : QQRHPrimitiveContentBridge
  zeroCones : CanonicalZeroConeBridge
  rhIffQQRH : _root_.RiemannHypothesis ↔ AllSlopeQQRH

theorem CZO_IFF_NATIVE_RH (N : NativeClosureData) :
    CONJECTURE_ZETA_ODD ↔ _root_.RiemannHypothesis :=
  (CZO_IFF_ALL_SLOPE_QQRH N.primitiveContent N.zeroCones).trans
    N.rhIffQQRH.symm

theorem GOAL_IFF_NATIVE_RH
    (hcomplete : IrrationalityToCanonicalAdmission) (N : NativeClosureData) :
    AllOddZetaIrrational ↔ _root_.RiemannHypothesis :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    (CZO_IFF_NATIVE_RH N)

/-- Actual external project predicates, with their original identity-atlas
dependencies. None is replaced by a newly named arbitrary proposition. -/
theorem CZO_NATIVE_IDENTITY_ATLAS (N : NativeClosureData) :
    (∀ X Y : ℕ, CONJECTURE_ZETA_ODD ↔ ATierHXY.HXY X Y) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierHXY.BanachExt) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierHXY.HilbertRep) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierHXY.HolExt) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierCayley.GolPhiCayleyZeroLoss) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierCayley.ZetaCayleyZeroLoss) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierCayley.GolPhiCayleySaturation) ∧
    (CONJECTURE_ZETA_ODD ↔ ATierCayley.GolPhiCayleyUnitEnergyPreservation) := by
  have h := CZO_IFF_NATIVE_RH N
  exact ⟨fun X Y => h.trans (ATierHXY.HXY_iff_nativeRH X Y).symm,
    h.trans ATierHXY.nativeRH_iff_banachExt,
    h.trans ATierHXY.nativeRH_iff_hilbertRep,
    h.trans ATierHXY.nativeRH_iff_holExt,
    h.trans ATierCayley.golPhiZeroLoss_iff_nativeRH.symm,
    h.trans ATierCayley.zetaZeroLoss_iff_nativeRH.symm,
    h.trans ATierCayley.saturation_iff_nativeRH.symm,
    h.trans ATierCayley.unitEnergyPreservation_iff_nativeRH.symm⟩

/-- The cross-character frontier is an explicit additional OPEN input. -/
theorem CZO_IFF_PRIMITIVE_DIRICHLET_GRH
    (N : NativeClosureData)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (hLift : D.frontier.generalizedCayleyLift) :
    CONJECTURE_ZETA_ODD ↔ D.closure.primitiveGRH :=
  (CZO_IFF_NATIVE_RH N).trans
    (D.frontier.nativeRH_iff_primitiveGRH hLift)

theorem CZO_DIRICHLET_IDENTITY_ATLAS
    (N : NativeClosureData)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (hLift : D.frontier.generalizedCayleyLift) :
    (CONJECTURE_ZETA_ODD ↔ D.closure.primitiveGRH) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.textbookGRH) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.dirichletLZerosOnLine) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.finiteDirichletFactorizationGRH) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.generalizedDirichletCayleyZeroLoss) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.generalizedDirichletCayleySaturation) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.generalizedDirichletCayleyUnitEnergyPreservation) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.completedPairSlitThetaCriticalZeroFree) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.completedPairSlitThetaCriticalLogDerivativeTotal) ∧
    (CONJECTURE_ZETA_ODD ↔ D.closure.completedPairActualCayleyObservableCriticalTotal) := by
  have hp := CZO_IFF_PRIMITIVE_DIRICHLET_GRH N D hLift
  have ht := hp.trans D.closure.primitiveGRH_iff_textbookGRH
  exact ⟨hp, ht,
    ht.trans D.closure.textbookGRH_iff_dirichletLZerosOnLine,
    hp.trans D.closure.primitiveGRH_iff_finiteFactorizationGRH,
    hp.trans D.closure.cayleyZeroLoss_iff_primitiveGRH.symm,
    hp.trans D.closure.cayleySaturation_iff_primitiveGRH.symm,
    hp.trans D.closure.cayleyUnitEnergy_iff_primitiveGRH.symm,
    hp.trans D.closure.completedPairZeroFree_iff_primitiveGRH.symm,
    hp.trans D.closure.completedPairLogDerivativeTotal_iff_primitiveGRH.symm,
    hp.trans D.closure.completedPairCayleyTotal_iff_primitiveGRH.symm⟩

/-- HVR propagation supplies the same frontier only with all three actual
adapter propositions retained. Relative propagation alone is insufficient. -/
theorem CZO_IFF_PRIMITIVE_DIRICHLET_GRH_OF_HVR_PROPAGATION
    (N : NativeClosureData)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (hDecomp : D.hvr.divisorDecompositionAdapter)
    (hBase : D.hvr.rhBaseAdapter)
    (hPrimitive : D.hvr.primitivePacketToGRHAdapter)
    (hRelative : D.hvr.relativePropagationFromBase) :
    CONJECTURE_ZETA_ODD ↔ D.closure.primitiveGRH :=
  CZO_IFF_PRIMITIVE_DIRICHLET_GRH N D
    (D.hvr.relativePropagation_to_generalizedCayleyLift
      hDecomp hBase hPrimitive hRelative)

/-- Actual donor objects and analytic providers. No target truth value and
no native-RH-to-family lift is hidden in this data record. -/
structure MasterClosureData where
  cayley : ATierGrandRHStructural.IdentityPackage
  family : LanglandsFamily
  plsi : GlobalPLSIAdapter family.nontrivialZero
  ahvr : PrincipalAHVR
  ahvrpnt : PrincipalAHVRPNT
  ahvrpntExtension : AHVRPNTFamilyExtension plsi ahvr ahvrpnt
  weightedReadout : WeightedArithmeticReadout ahvrpntExtension
  arithmetic : GrandRHArithmeticSkeleton.AutomorphicData
  alignment : ArithmeticPLSIAlignment arithmetic family
  arithmeticEquivalence : GrandRHArithmeticSkeleton.EquivalenceConditions arithmetic

/-- Reuse the actual selected master package. The builder does not create a
new family or assume a second independent master-data axiom. -/
def MasterClosureData.ofExistingMaster
    (M : SoftATierExactPLSIMasterClosure.ExactMasterBridgePackage) :
    MasterClosureData where
  cayley := SoftATierExactPLSIMasterClosure.cayleyIdentities
  family := SoftATierExactPLSIMasterClosure.langlandsFamily
  plsi := M.globalAdapter
  ahvr := SoftATierExactPLSIMasterClosure.exactAHVR
  ahvrpnt := SoftATierExactPLSIMasterClosure.exactAHVRPNT
  ahvrpntExtension := M.ahvrpntExtension
  weightedReadout := M.weightedReadout
  arithmetic := M.arithmeticData
  alignment := M.arithmeticAlignment
  arithmeticEquivalence := M.arithmeticEquivalence

/-- The literal already registered master package supplies the donor data. -/
abbrev existingMasterData : MasterClosureData :=
  MasterClosureData.ofExistingMaster
    SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

/-- The remaining OPEN axes for the literal existing master selection.
The existing TR/CM positive-reduction axiom is reused; no new reduction or
arbitrary master-family selection is hidden in this record. -/
structure ExistingMasterFrontierData where
  generalizedCayleyLift :
    ATierableDirichletGRHIdentities.identities.frontier.generalizedCayleyLift
  dirichletDedekind :
    DirichletDedekindBridgePackage
      ATierableDirichletGRHIdentities.identities.closure
      ExactATierableEndpointReuseAssembly.publishedTRCMDedekindFamily
  dedekindEmbedding :
    DedekindSubfamilyEmbedding
      ExactATierableEndpointReuseAssembly.publishedTRCMDedekindFamily
      SoftATierExactPLSIMasterClosure.langlandsFamily

def ExistingMasterFrontierData.fullChain (F : ExistingMasterFrontierData) :
    RHDirichletDedekindGrandFullEquivalenceChain
      SoftATierExactPLSIMasterClosure.cayleyIdentities
      ATierableDirichletGRHIdentities.identities
      ExactATierableEndpointReuseAssembly.publishedTRCMDedekindFamily
      SoftATierExactPLSIMasterClosure.langlandsFamily :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
    SoftATierExactPLSIMasterClosure.cayleyIdentities
    ATierableDirichletGRHIdentities.identities
    F.dirichletDedekind
    (FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_POSITIVE_REDUCTION
      SoftATierExactPLSIMasterClosure.cayleyIdentities
      ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint.positiveReduction
      F.dedekindEmbedding)
    F.generalizedCayleyLift

theorem ExistingMasterFrontierData.nativeRH_iff_family
    (F : ExistingMasterFrontierData) :
    _root_.RiemannHypothesis ↔ GRAND_RH_PLUS existingMasterData.family :=
  F.fullChain.nativeRH_iff_grandRHPlus

/-- A separately supplied actual-family equivalence is the visible boundary.
The existing Dirichlet/Dedekind full chain supplies precisely this argument. -/
theorem CZO_IFF_MASTER_PLSI
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family) :
    CONJECTURE_ZETA_ODD ↔ GlobalConservation M.plsi :=
  ((CZO_IFF_NATIVE_RH N).trans hFamily).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH M.family M.plsi).symm

theorem CZO_IFF_MASTER_AHVRPNT_EXHAUSTION
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family) :
    CONJECTURE_ZETA_ODD ↔
      AHVRPNTUniversalResolventExhaustion M.weightedReadout :=
  (CZO_IFF_MASTER_PLSI N M hFamily).trans
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).symm

theorem CZO_IFF_MASTER_FINITE_ARITHMETIC
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family) :
    CONJECTURE_ZETA_ODD ↔
      GrandRHArithmeticSkeleton.FiniteArithmeticBound M.arithmetic :=
  (CZO_IFF_MASTER_PLSI N M hFamily).trans
    (PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND M.arithmetic M.family M.plsi
      M.alignment M.arithmeticEquivalence)

/-- All five actual family Cayley/QQRH criteria share the same explicit
native-to-family bridge; they are not identified with an arithmetic model. -/
theorem CZO_MASTER_CAYLEY_QQRH_ATLAS
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family) :
    (CONJECTURE_ZETA_ODD ↔ FamilyCayleyZeroLoss M.cayley M.family) ∧
    (CONJECTURE_ZETA_ODD ↔ FamilyCayleySaturation M.cayley M.family) ∧
    (CONJECTURE_ZETA_ODD ↔ FamilyCayleyUnitEnergyPreservation M.cayley M.family) ∧
    (CONJECTURE_ZETA_ODD ↔ FamilyAllSlopeQQRH M.family) ∧
    (CONJECTURE_ZETA_ODD ↔ FamilyCofinalSlopeQQRH M.family) := by
  have h := CZO_IFF_MASTER_PLSI N M hFamily
  have hA := PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS M.cayley M.family M.plsi
  exact ⟨h.trans hA.1, h.trans hA.2.1, h.trans hA.2.2.1,
    h.trans hA.2.2.2.1, h.trans hA.2.2.2.2⟩

/-- The actual L2/Hardy/Gram/Jensen atlas needs its own analytic providers. -/
theorem CZO_MASTER_L2_HARDY_GRAM_JENSEN_ATLAS
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family)
    (H : GrandRHArithmeticSkeleton.L2AtlasConditions M.arithmetic) :
    (CONJECTURE_ZETA_ODD ↔
      ∀ D, GrandRHArithmeticSkeleton.InverseEnergyAt M.arithmetic D) ∧
    (CONJECTURE_ZETA_ODD ↔
      ∀ D, GrandRHArithmeticSkeleton.HardyApproximationAt M.arithmetic D) ∧
    (CONJECTURE_ZETA_ODD ↔
      ∀ D, GrandRHArithmeticSkeleton.GramClosureAt M.arithmetic D) ∧
    (CONJECTURE_ZETA_ODD ↔
      ∀ D, GrandRHArithmeticSkeleton.JensenClosureAt M.arithmetic D) := by
  have h := ((CZO_IFF_NATIVE_RH N).trans hFamily).trans
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH M.arithmetic M.family M.alignment)
  have hA := GrandRHArithmeticSkeleton.GRAND_RH_ARITHMETIC_ATLAS
    M.arithmetic M.arithmeticEquivalence H
  exact ⟨h.trans hA.1, h.trans hA.2.1,
    h.trans hA.2.2.1, h.trans hA.2.2.2.1⟩

/-- Ramanujan remains part of a conjunction node. The actual HVR transport
and central-character unitarity justify adjoining that node to global PLSI. -/
theorem CZO_MASTER_HVR_SATAKE_ATLAS
    (N : NativeClosureData) (M : MasterClosureData)
    (hFamily : _root_.RiemannHypothesis ↔ GRAND_RH_PLUS M.family)
    (H : HVRPositiveResolvent) {V : Type} (S : V → SatakeDatum)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport H M.family S)
    (hUnit : ∀ v, CentralCharacterUnitary (S v)) :
    (CONJECTURE_ZETA_ODD ↔ GLOBAL_LOCAL_PLSI_CONSERVATION M.plsi L) ∧
    (CONJECTURE_ZETA_ODD ↔ GRAND_RH_PLUS M.family ∧ RAMANUJAN_GL S) := by
  have h := (CZO_IFF_MASTER_PLSI N M hFamily).trans
    (GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
      H M.family S M.plsi L T hUnit)
  exact ⟨h, h.trans
    (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
      M.family S M.plsi L)⟩

/-- A literal adjacent equivalence chain from the goal to finite prime
arithmetic. All Dedekind-facing frontier obligations remain in the supplied
project chain; the old master package alone does not close that frontier. -/
theorem GOAL_PROJECT_MASTER_CHAIN
    (hcomplete : IrrationalityToCanonicalAdmission)
    (N : NativeClosureData) (M : MasterClosureData)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (K : DedekindFamily)
    (C : RHDirichletDedekindGrandFullEquivalenceChain
      M.cayley D K M.family) :
    (AllOddZetaIrrational ↔ CONJECTURE_ZETA_ODD) ∧
    (CONJECTURE_ZETA_ODD ↔ AllSlopeQQRH) ∧
    (AllSlopeQQRH ↔ _root_.RiemannHypothesis) ∧
    (_root_.RiemannHypothesis ↔ D.closure.primitiveGRH) ∧
    (D.closure.primitiveGRH ↔ D.closure.textbookGRH) ∧
    (D.closure.textbookGRH ↔ D.closure.finiteDirichletFactorizationGRH) ∧
    (D.closure.finiteDirichletFactorizationGRH ↔ C.cyclotomicDedekindRH) ∧
    (C.cyclotomicDedekindRH ↔ C.abelianQDedekindRH) ∧
    (C.abelianQDedekindRH ↔ DEDEKIND_RH K) ∧
    (DEDEKIND_RH K ↔ GRAND_RH_PLUS M.family) ∧
    (GRAND_RH_PLUS M.family ↔ GlobalConservation M.plsi) ∧
    (GlobalConservation M.plsi ↔
      AHVRPNTUniversalResolventExhaustion M.weightedReadout) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      GrandRHArithmeticSkeleton.FiniteArithmeticBound M.arithmetic) := by
  have hFinite := PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND
    M.arithmetic M.family M.plsi M.alignment M.arithmeticEquivalence
  have hExhaust := AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout
  exact ⟨ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete,
    CZO_IFF_ALL_SLOPE_QQRH N.primitiveContent N.zeroCones,
    N.rhIffQQRH.symm, C.nativeRH_iff_primitiveGRH,
    C.primitiveGRH_iff_textbookGRH, C.textbookGRH_iff_finiteFactorizationGRH,
    C.finiteFactorizationGRH_iff_cyclotomicDedekindRH,
    C.cyclotomicDedekindRH_iff_abelianQDedekindRH,
    C.abelianQDedekindRH_iff_allDedekindRH, C.allDedekindRH_iff_grandRHPlus,
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH M.family M.plsi).symm,
    hExhaust.symm, hExhaust.trans hFinite⟩

/-- OPEN reverse sharp-reconstruction bridge. The existing sharp theorem
has the opposite direction and retains all CharacterSharpCutoffProviders. -/
def SharpReconstructionReverseBridge : Prop :=
  PoissonLelong.PrimitiveDirichletGRH →
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL

structure SharpClosureData
    (D : ATierableDirichletGRHIdentities.IdentityPackage) where
  providers : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → AHVRPNTSharpCutoff.CharacterSharpCutoffProviders χ
  primitiveIdentification :
    PoissonLelong.PrimitiveDirichletGRH ↔ D.closure.primitiveGRH
  reconstructionReverse : SharpReconstructionReverseBridge

theorem CZO_IFF_SHARP_AHVRPNT
    (N : NativeClosureData)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (hLift : D.frontier.generalizedCayleyLift)
    (S : SharpClosureData D) :
    CONJECTURE_ZETA_ODD ↔ AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL := by
  have h := (CZO_IFF_PRIMITIVE_DIRICHLET_GRH N D hLift).trans
    S.primitiveIdentification.symm
  apply h.trans
  constructor
  · exact S.reconstructionReverse
  · exact AHVRPNTSharpCutoff.AHVRPNT_SHARP_CUTOFF_TO_GRH S.providers

end AttackOnZeta.ConjecturalClosureProject
