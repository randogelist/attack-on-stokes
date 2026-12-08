import MasterPackage.LanglandsIntegration_uncompiled
import LanglandsAssembly.GrandRHCompletedEquivalence
import LanglandsAssembly.GrandRHNativeDensity
import LanglandsAssembly.GrandRHNativeAAUR

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsArithmeticFaces

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open GrandRHNativeDensity
open GrandRHNativeAAUR
open GrandRHNativeAnalyticClosure
open GrandRHTaylorEquivalence
open GrandRHCompletedEquivalence
open LanglandsIntegration

/-! All arithmetic faces use the exact same arithmetic family as the strict
Langlands master. No selected Soft-A bridge or target proof is consumed. -/

theorem UNIVERSAL_PLSI_IFF_FINITE_PRIME_LAGUERRE
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ FiniteArithmeticBound M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_GRAND_RH C M E).trans
    ((PLSIAxiomatic.GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      M.arithmeticData C.langlandsFamily M.arithmeticAlignment).trans
      (GRAND_RH_iff_finiteArithmeticBound M.arithmeticData M.arithmeticEquivalence))

theorem UNIVERSAL_PLSI_IFF_WEIGHTED_L1
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ AutomorphicWeightedL1 M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_FINITE_PRIME_LAGUERRE C M E).trans
    (finiteArithmeticBound_iff_weightedL1 M.arithmeticData)

theorem UNIVERSAL_PLSI_IFF_WEIGHTED_L2
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ AutomorphicWeightedL2 M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L1 C M E).trans
    (automorphicWeightedL2_iff_weightedL1 M.arithmeticData).symm

theorem UNIVERSAL_PLSI_IFF_CIRCLE_MOMENTS
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ AutomorphicCircleMoments M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L2 C M E).trans
    (automorphicCircleMoments_iff_weightedL2 M.arithmeticData).symm

theorem UNIVERSAL_PLSI_IFF_AAUR
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ AutomorphicAAUR M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L2 C M E).trans
    (automorphicAAUR_iff_weightedL2 M.arithmeticData).symm

def AutomorphicToeplitz (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, PositiveToeplitz (finitePrimeLaguerre A D)

theorem AUTOMORPHIC_TOEPLITZ_IFF_WEIGHTED_L1 (A : AutomorphicData) :
    AutomorphicToeplitz A ↔ AutomorphicWeightedL1 A := by
  constructor
  · intro h D
    exact (positiveToeplitz_iff_weightedL1 (finitePrimeLaguerre A D)).mp (h D)
  · intro h D
    exact (positiveToeplitz_iff_weightedL1 (finitePrimeLaguerre A D)).mpr (h D)

theorem UNIVERSAL_PLSI_IFF_TOEPLITZ
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ AutomorphicToeplitz M.arithmeticData :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L1 C M E).trans
    (AUTOMORPHIC_TOEPLITZ_IFF_WEIGHTED_L1 M.arithmeticData).symm

/-- Bernstein-growth HVR is a separate explicit input, not identified with
the positive-resolvent HVR object merely because both use the same name. -/
theorem UNIVERSAL_PLSI_IFF_HVR_TRANSFER
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (V : HVRBernsteinGrowth) :
    GlobalConservation M.universalAdapter ↔ AutomorphicHVRTransfer M.arithmeticData V :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L1 C M E).trans
    (automorphicHVR_iff_weightedL1 M.arithmeticData V).symm

/-- Data and exact analytic readout for the literal completed-L universe.
Coverage in both directions is needed for an equivalence. -/
structure CompletedArithmeticExtension (A : AutomorphicData) where
  completed : CompletedData A
  universe : CompletedAutomorphicUniverse
  coverage : ExactCompletedCoverage completed universe
  exhaustive : ExhaustiveCompletedCoverage coverage
  continuation : PrimeCayleyContinuationInputs A
  diskExact : ContinuationDiskExactness A continuation.continuation
  rightExact : CompletedRightExactness A completed

theorem UNIVERSAL_PLSI_IFF_COMPLETED_GRAND_RH
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (X : CompletedArithmeticExtension M.arithmeticData) :
    GlobalConservation M.universalAdapter ↔ GRAND_RH_COMPLETED_ON X.universe :=
  (UNIVERSAL_PLSI_IFF_WEIGHTED_L2 C M E).trans
    (GRAND_RH_COMPLETED_ON_IFF_WEIGHTED_L2
      M.arithmeticData X.completed X.universe X.coverage X.exhaustive
      X.continuation X.diskExact X.rightExact).symm

structure ArithmeticFaceAtlas
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) : Prop where
  finite : GlobalConservation M.universalAdapter ↔ FiniteArithmeticBound M.arithmeticData
  weightedL1 : GlobalConservation M.universalAdapter ↔ AutomorphicWeightedL1 M.arithmeticData
  weightedL2 : GlobalConservation M.universalAdapter ↔ AutomorphicWeightedL2 M.arithmeticData
  toeplitz : GlobalConservation M.universalAdapter ↔ AutomorphicToeplitz M.arithmeticData
  circle : GlobalConservation M.universalAdapter ↔ AutomorphicCircleMoments M.arithmeticData
  aaur : GlobalConservation M.universalAdapter ↔ AutomorphicAAUR M.arithmeticData

theorem ARITHMETIC_FACE_ATLAS
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    ArithmeticFaceAtlas C M where
  finite := UNIVERSAL_PLSI_IFF_FINITE_PRIME_LAGUERRE C M E
  weightedL1 := UNIVERSAL_PLSI_IFF_WEIGHTED_L1 C M E
  weightedL2 := UNIVERSAL_PLSI_IFF_WEIGHTED_L2 C M E
  toeplitz := UNIVERSAL_PLSI_IFF_TOEPLITZ C M E
  circle := UNIVERSAL_PLSI_IFF_CIRCLE_MOMENTS C M E
  aaur := UNIVERSAL_PLSI_IFF_AAUR C M E

end MasterPackage.LanglandsArithmeticFaces

#print axioms MasterPackage.LanglandsArithmeticFaces.ARITHMETIC_FACE_ATLAS
#print axioms MasterPackage.LanglandsArithmeticFaces.UNIVERSAL_PLSI_IFF_COMPLETED_GRAND_RH
#print axioms MasterPackage.LanglandsArithmeticFaces.UNIVERSAL_PLSI_IFF_HVR_TRANSFER
