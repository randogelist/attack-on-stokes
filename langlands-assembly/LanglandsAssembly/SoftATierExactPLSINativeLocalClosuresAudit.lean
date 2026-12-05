import LanglandsAssembly.SoftATierExactPLSINativeLocalClosures

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIFourierFrontier
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness
open SoftATierExactPLSINativeLocalClosures

/-!
# Native local-closure audit

The selected native Fourier core must contain circle moments without a
`DensityFourierExchange` argument.  The selected balanced-moment route must
contain a theorem-constructed radial amplification with the fixed witness
`k = 1`, rather than a new provider axiom.

This audit introduces neither radial completeness nor a target RH/Ramanujan
inhabitant.  Those global conditions remain explicit theorem arguments.
-/

/-- The legacy predicate and the native-density predicate are definitionally
identical. -/
example (A : AutomorphicData) :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments A ↔
      GrandRHNativeDensity.AutomorphicCircleMoments A :=
  legacyCircleMoments_iff_nativeCircleMoments A

/-- Circle moments now join weighted L2 without a density-exchange provider. -/
example (A : AutomorphicData) :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments A ↔
      AutomorphicWeightedL2 A :=
  automorphicCircleMoments_iff_weightedL2_native A

/-- The native Fourier core exists for an arbitrary exact master package. -/
example (M : MasterPackage) : NativeCoreFourierAtlas M :=
  nativeCoreFourierAtlas M

/-- Circle moments are a field of the condition-free native core. -/
example (M : MasterPackage) :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments
        M.arithmeticData ↔
      GRAND_RH_PLUS selectedGrandFamily :=
  (nativeCoreFourierAtlas M).circleMomentsIffGrand

/-- Any native Fourier anchor reconstructs the exact proof-carrying master. -/
example (M : MasterPackage) (h : NativeFourierAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  formalPropertiesOfNativeFourierAnchor M h

/-- Literal completed RH still requires its separately visible completion
extension, but no density-exchange argument. -/
example (M : MasterPackage)
    (C : CompletedFourierExtension M)
    (h : NativeFourierAnchor M) :
    GRAND_RH_COMPLETED C.completedData ∧
      GRAND_RH_COMPLETED_ON C.universe :=
  ⟨completedRH_of_nativeFourierAnchor M C h,
    completedRHOn_of_nativeFourierAnchor M C h⟩

/-- The radial-to-balanced amplification is a theorem for every Satake family. -/
example {V : Type} (S : V → SatakeDatum) :
    RadialToBalancedMomentAmplification S :=
  SATAKE_RADIAL_TO_BALANCED_MOMENT_AMPLIFICATION_NATIVE S

/-- Radial completeness now yields balanced-moment completeness without an
extra amplification argument. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S) :
    SatakeBalancedMomentCompleteness F S :=
  nativeBalancedMomentCompletenessOfRadialCompleteness F S C

/-- The resulting radial route factors through balanced moments and closes the
same conditional Grand-RH-plus/Ramanujan equivalence. -/
example
    (M : MasterPackage)
    (C : SatakeRadialCompleteness selectedGrandFamily M.satake) :
    GRAND_RH_PLUS selectedGrandFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_NATIVE_BALANCED_RADIAL_COMPLETENESS M C

/-- Both local closures are available together for the selected exact master. -/
example :
    Nonempty (NativeLocalClosurePackage exactMasterBridgePackage) :=
  SOFT_A_TIER_EXACT_PLSI_NATIVE_LOCAL_CLOSURES

/-
Audit goals:

* native density removes the old exchange premise from the circle-moment core;
* the radial amplification has no custom axiom dependency;
* global radial completeness remains an ordinary theorem argument;
* selected closure still exposes the pre-existing exact master provider, but no
  new RH, Ramanujan, or density-exchange axiom.
-/
#print axioms LanglandsAssembly.GrandRHNativeDensity.circleMoments_iff_weightedL2_native
#print axioms LanglandsAssembly.GrandRHNativeDensity.automorphicCircleMoments_iff_weightedL2
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.legacyCircleMoments_iff_nativeCircleMoments
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.automorphicCircleMoments_iff_weightedL2_native
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.nativeCoreFourierAtlas
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.grandRHPlusOfNativeFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.formalPropertiesOfNativeFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.completedRH_of_nativeFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.completedRHOn_of_nativeFourierAnchor
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.SATAKE_RADIAL_TO_BALANCED_MOMENT_AMPLIFICATION_NATIVE
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.nativeBalancedMomentCompletenessOfRadialCompleteness
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_NATIVE_BALANCED_RADIAL_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.nativeLocalClosurePackage
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.selectedNativeLocalClosurePackage
#print axioms LanglandsAssembly.SoftATierExactPLSINativeLocalClosures.SOFT_A_TIER_EXACT_PLSI_NATIVE_LOCAL_CLOSURES
#print axioms LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

end LanglandsAssembly
