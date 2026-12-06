import LanglandsAssembly.SoftATierExactPLSIMinimalFrontier
import LanglandsAssembly.GrandRHNativeCircle

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIFourierFrontier

open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIMinimalFrontier

/-!
# Exact PLSI Fourier and native-circle frontier

The exact PLSI minimal frontier already normalizes the finite prime--Laguerre
bound to the selected Grand-RH-plus pivot.  This module attaches the native
Fourier-circle criteria to that same pivot.

The weighted L1, weighted L2, positive Toeplitz, and registered-HVR nodes need
no new selected input.  Circle moments require only the explicit density-series
integral exchange; the normalized circle base itself is now constructed in
`GrandRHNativeCircle`.  Literal completed-L RH requires an explicit completion
and right-zero exactness package.

No selected density-exchange package and no selected completed-L package is
asserted here.  The selected endpoint is therefore the reverse-condition-free
Fourier core, suitable for further source replacement without claiming an
unconditional RH theorem.
-/

/-- The exact master-provider type used throughout this frontier. -/
abbrev MasterPackage :=
  SoftATierExactPLSIMasterClosure.ExactMasterBridgePackage

/-- Exact selected Grand family and Cayley identities. -/
abbrev exactLanglandsFamily : LanglandsFamily :=
  ExactATierableEndpointReuseAssembly.exactProjectLanglandsFamily

abbrev exactCayley : ATierGrandRHStructural.IdentityPackage :=
  ExactATierableEndpointReuseAssembly.exactCayleyIdentities

/-- The exact registered Bernstein-growth HVR endpoint. -/
abbrev exactHVRBernstein : HVRBernsteinGrowth :=
  ExactATierableEndpointReuseAssembly.registeredProjectEndpoints.native.hvrBernstein

/-- Pointwise Toeplitz positivity for every selected arithmetic datum. -/
def AutomorphicPositiveToeplitz (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, PositiveToeplitz (finitePrimeLaguerre A D)

/-- Circle-moment realization for every selected arithmetic datum. -/
def AutomorphicCircleMoments (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, CircleMoments (finitePrimeLaguerre A D)

/--
The only remaining analytic input for the native-circle realization: exchange
of the density Fourier series with the constructed normalized Haar integral.
-/
def AutomorphicDensityFourierExchange (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, ∀ b : ℝ, 1 < b →
    DensityFourierExchange
      (finitePrimeLaguerre A D) b nativeCircleFourierBase

/-- Finite arithmetic growth is exactly automorphic weighted L2. -/
theorem finiteArithmeticBound_iff_automorphicWeightedL2
    (A : AutomorphicData) :
    FiniteArithmeticBound A ↔ AutomorphicWeightedL2 A :=
  (finiteArithmeticBound_iff_weightedL1 A).trans
    (automorphicWeightedL2_iff_weightedL1 A).symm

/-- Automorphic positive Toeplitz is exactly automorphic weighted L2. -/
theorem automorphicPositiveToeplitz_iff_weightedL2
    (A : AutomorphicData) :
    AutomorphicPositiveToeplitz A ↔ AutomorphicWeightedL2 A := by
  constructor
  · intro h D
    exact (positiveToeplitz_iff_weightedL2
      (finitePrimeLaguerre A D)).1 (h D)
  · intro h D
    exact (positiveToeplitz_iff_weightedL2
      (finitePrimeLaguerre A D)).2 (h D)

/-- Registered-HVR transfer is exactly automorphic weighted L2. -/
theorem automorphicHVR_iff_weightedL2
    (A : AutomorphicData) (V : HVRBernsteinGrowth) :
    AutomorphicHVRTransfer A V ↔ AutomorphicWeightedL2 A :=
  (automorphicHVR_iff_weightedL1 A V).trans
    (automorphicWeightedL2_iff_weightedL1 A).symm

/-- Under the explicit exchange condition, native circle moments are weighted L2. -/
theorem automorphicCircleMoments_iff_weightedL2
    (A : AutomorphicData)
    (E : AutomorphicDensityFourierExchange A) :
    AutomorphicCircleMoments A ↔ AutomorphicWeightedL2 A := by
  constructor
  · intro h D
    exact (circleMoments_iff_weightedL2_nativeBase
      (finitePrimeLaguerre A D) (E D)).1 (h D)
  · intro h D
    exact (circleMoments_iff_weightedL2_nativeBase
      (finitePrimeLaguerre A D) (E D)).2 (h D)

/--
Fourier criteria already equivalent to the selected Grand-RH-plus pivot without
any density-exchange or completed-L extension.
-/
structure CoreFourierAtlas (M : MasterPackage) where
  weightedL1IffGrand :
    AutomorphicWeightedL1 M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily
  weightedL2IffGrand :
    AutomorphicWeightedL2 M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily
  positiveToeplitzIffGrand :
    AutomorphicPositiveToeplitz M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily
  registeredHVRIffGrand :
    AutomorphicHVRTransfer M.arithmeticData exactHVRBernstein ↔
      GRAND_RH_PLUS exactLanglandsFamily

/-- Construct the reverse-condition-free Fourier core. -/
def coreFourierAtlas (M : MasterPackage) : CoreFourierAtlas M := by
  let core : CoreEquivalenceAtlas M := coreEquivalenceAtlas M
  have hL1 :
      AutomorphicWeightedL1 M.arithmeticData ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    (finiteArithmeticBound_iff_weightedL1 M.arithmeticData).symm.trans
      core.finiteArithmeticIffGrand
  have hL2 :
      AutomorphicWeightedL2 M.arithmeticData ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    (finiteArithmeticBound_iff_automorphicWeightedL2
      M.arithmeticData).symm.trans core.finiteArithmeticIffGrand
  exact
    { weightedL1IffGrand := hL1
      weightedL2IffGrand := hL2
      positiveToeplitzIffGrand :=
        (automorphicPositiveToeplitz_iff_weightedL2
          M.arithmeticData).trans hL2
      registeredHVRIffGrand :=
        (automorphicHVR_iff_weightedL2
          M.arithmeticData exactHVRBernstein).trans hL2 }

/-- Native-circle extension of the core under the explicit exchange condition. -/
structure CircleFourierAtlas
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData) where
  core : CoreFourierAtlas M
  circleMomentsIffGrand :
    AutomorphicCircleMoments M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily

/-- Construct the circle-moment extension without adding a selected axiom. -/
def circleFourierAtlas
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData) :
    CircleFourierAtlas M E :=
  { core := coreFourierAtlas M
    circleMomentsIffGrand :=
      (automorphicCircleMoments_iff_weightedL2 M.arithmeticData E).trans
        (coreFourierAtlas M).weightedL2IffGrand }

/--
Optional literal completed-L extension.  Its fields are completion data,
right-zero exactness, and exact coverage; no completed-RH inhabitant is stored.
-/
structure CompletedFourierExtension (M : MasterPackage) where
  completedData : CompletedData M.arithmeticData
  exactRight :
    CompletedRightExactness M.arithmeticData completedData
  automorphicUniverse : CompletedAutomorphicUniverse
  coverage : ExactCompletedCoverage completedData automorphicUniverse

/-- Literal completed RH is equivalent to the selected Grand-RH-plus pivot. -/
theorem completedRH_iff_grandRHPlus
    (M : MasterPackage) (C : CompletedFourierExtension M) :
    GRAND_RH_COMPLETED C.completedData ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  (completedRH_iff_automorphicWeightedL2
    M.arithmeticData C.completedData
    M.arithmeticEquivalence.forward.tail
    M.arithmeticEquivalence.forward.obstruction
    M.arithmeticEquivalence.noRightZeroTaylorControl
    C.exactRight).trans
      (coreFourierAtlas M).weightedL2IffGrand

/-- Grand-RH-plus gives the covered all-automorphic completed target. -/
theorem completedRHOn_of_grandRHPlus
    (M : MasterPackage) (C : CompletedFourierExtension M)
    (hGrand : GRAND_RH_PLUS exactLanglandsFamily) :
    GRAND_RH_COMPLETED_ON C.automorphicUniverse :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2
    M.arithmeticData C.completedData C.automorphicUniverse C.coverage
    M.arithmeticEquivalence.forward.tail
    M.arithmeticEquivalence.forward.obstruction
    ((coreFourierAtlas M).weightedL2IffGrand.mpr hGrand)

/-- Any native Fourier criterion may be used as a visible replacement anchor. -/
inductive FourierAnchor
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData) : Type
  | weightedL1
      (h : AutomorphicWeightedL1 M.arithmeticData)
  | weightedL2
      (h : AutomorphicWeightedL2 M.arithmeticData)
  | positiveToeplitz
      (h : AutomorphicPositiveToeplitz M.arithmeticData)
  | registeredHVR
      (h : AutomorphicHVRTransfer M.arithmeticData exactHVRBernstein)
  | circleMoments
      (h : AutomorphicCircleMoments M.arithmeticData)

/-- Normalize any Fourier anchor to the selected Grand-RH-plus pivot. -/
def grandRHPlusOfFourierAnchor
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (h : FourierAnchor M E) :
    GRAND_RH_PLUS exactLanglandsFamily := by
  let A : CircleFourierAtlas M E := circleFourierAtlas M E
  cases h with
  | weightedL1 h => exact A.core.weightedL1IffGrand.mp h
  | weightedL2 h => exact A.core.weightedL2IffGrand.mp h
  | positiveToeplitz h => exact A.core.positiveToeplitzIffGrand.mp h
  | registeredHVR h => exact A.core.registeredHVRIffGrand.mp h
  | circleMoments h => exact A.circleMomentsIffGrand.mp h

/-- Reconstruct the complete proof-carrying exact master from a Fourier anchor. -/
def formalPropertiesOfFourierAnchor
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (h : FourierAnchor M E) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus
    M (grandRHPlusOfFourierAnchor M E h)

/-- A Fourier anchor also closes literal completed RH under the explicit extension. -/
theorem completedRH_of_fourierAnchor
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (C : CompletedFourierExtension M)
    (h : FourierAnchor M E) :
    GRAND_RH_COMPLETED C.completedData :=
  (completedRH_iff_grandRHPlus M C).2
    (grandRHPlusOfFourierAnchor M E h)

/-- A Fourier anchor reaches the covered completed automorphic universe. -/
theorem completedRHOn_of_fourierAnchor
    (M : MasterPackage)
    (E : AutomorphicDensityFourierExchange M.arithmeticData)
    (C : CompletedFourierExtension M)
    (h : FourierAnchor M E) :
    GRAND_RH_COMPLETED_ON C.automorphicUniverse :=
  completedRHOn_of_grandRHPlus M C
    (grandRHPlusOfFourierAnchor M E h)

/-- The selected exact master already exposes the Fourier core without new inputs. -/
def selectedCoreFourierAtlas :
    CoreFourierAtlas exactMasterBridgePackage :=
  coreFourierAtlas exactMasterBridgePackage

/-- Public Soft A-Tier witness for the selected native Fourier core. -/
theorem SOFT_A_TIER_EXACT_PLSI_FOURIER_CORE :
    Nonempty (CoreFourierAtlas exactMasterBridgePackage) :=
  ⟨selectedCoreFourierAtlas⟩

end SoftATierExactPLSIFourierFrontier
end LanglandsAssembly
