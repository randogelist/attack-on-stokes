import LanglandsAssembly.SoftATierExactPLSIFourierFrontier

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIFourierFrontier

/-!
# Exact PLSI Fourier/native-circle frontier audit

The selected Fourier core must be constructible without a density-exchange
axiom, a completed-L provider, or a fresh RH inhabitant.  Circle moments and
literal completed-L RH remain separately parameterized by their exact analytic
extensions.
-/

/-- Finite arithmetic and weighted L2 are generically equivalent. -/
example (A : AutomorphicData) :
    FiniteArithmeticBound A ↔ AutomorphicWeightedL2 A :=
  finiteArithmeticBound_iff_automorphicWeightedL2 A

/-- Toeplitz positivity is generically equivalent to weighted L2. -/
example (A : AutomorphicData) :
    AutomorphicPositiveToeplitz A ↔ AutomorphicWeightedL2 A :=
  automorphicPositiveToeplitz_iff_weightedL2 A

/-- The exact registered Bernstein HVR endpoint joins the weighted L2 node. -/
example (A : AutomorphicData) :
    AutomorphicHVRTransfer A exactHVRBernstein ↔
      AutomorphicWeightedL2 A :=
  automorphicHVR_iff_weightedL2 A exactHVRBernstein

/-- Circle moments require only the explicit density-series exchange. -/
example (A : AutomorphicData)
    (E : AutomorphicDensityFourierExchange A) :
    AutomorphicCircleMoments A ↔ AutomorphicWeightedL2 A :=
  automorphicCircleMoments_iff_weightedL2 A E

/-- The reverse-condition-free Fourier core exists for any exact master. -/
example (M : MasterPackage) : CoreFourierAtlas M :=
  coreFourierAtlas M

/-- The selected exact master exposes that core without a new selected input. -/
example : Nonempty (CoreFourierAtlas exactMasterBridgePackage) :=
  SOFT_A_TIER_EXACT_PLSI_FOURIER_CORE

/-- The native-circle atlas remains generic in the density exchange. -/
example (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData) :
    CircleFourierAtlas M E :=
  circleFourierAtlas M E

/-- Literal completed RH joins the pivot only through the explicit extension. -/
example (M : MasterPackage) (C : CompletedFourierExtension M) :
    GRAND_RH_COMPLETED C.completedData ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  completedRH_iff_grandRHPlus M C

/-- The covered completed universe is a forward theorem from Grand-RH-plus. -/
example (M : MasterPackage) (C : CompletedFourierExtension M)
    (hGrand : GRAND_RH_PLUS exactLanglandsFamily) :
    GRAND_RH_COMPLETED_ON C.universe :=
  completedRHOn_of_grandRHPlus M C hGrand

/-- Any explicit Fourier anchor reconstructs the exact proof-carrying master. -/
example (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (h : FourierAnchor M E) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfFourierAnchor M E h

/-- A Fourier anchor also reconstructs literal completed RH when supplied. -/
example (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (C : CompletedFourierExtension M)
    (h : FourierAnchor M E) :
    GRAND_RH_COMPLETED C.completedData ∧
      GRAND_RH_COMPLETED_ON C.universe :=
  ⟨completedRH_of_fourierAnchor M E C h,
    completedRHOn_of_fourierAnchor M E C h⟩

/-
Audit goals:

* the scalar and automorphic Fourier equivalences are theorem-only;
* the selected core exposes only the existing exact master package and reused
  registered endpoints;
* density exchange is required only by the circle-moment extension;
* completion/right-exactness/coverage are required only by completed-L nodes;
* no selected density-exchange or completed-L extension is asserted.
-/
#print axioms LanglandsAssembly.GrandRHNativeCircle.nativeCircleFourierBase
#print axioms LanglandsAssembly.GrandRHNativeCircle.weightedL2_iff_weightedL1
#print axioms LanglandsAssembly.GrandRHNativeCircle.positiveToeplitz_iff_weightedL2
#print axioms LanglandsAssembly.GrandRHNativeCircle.circleMoments_iff_weightedL2_nativeBase
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.finiteArithmeticBound_iff_automorphicWeightedL2
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.automorphicPositiveToeplitz_iff_weightedL2
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.automorphicHVR_iff_weightedL2
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.automorphicCircleMoments_iff_weightedL2
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.coreFourierAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.circleFourierAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.completedRH_iff_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.completedRHOn_of_grandRHPlus
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.grandRHPlusOfFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.formalPropertiesOfFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.completedRH_of_fourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.completedRHOn_of_fourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.selectedCoreFourierAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSIFourierFrontier.SOFT_A_TIER_EXACT_PLSI_FOURIER_CORE
#print axioms LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

end LanglandsAssembly
