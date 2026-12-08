import MasterPackage.LanglandsCompletionResidual_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsSpectralReplacement

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open PLSIAxiomatic
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open GrandRHNativeDensity
open GrandRHNativeAAUR
open LanglandsIntegration
open LanglandsArithmeticFaces
open LanglandsRHCoverage
open LanglandsUnified
open NativeCayleyMinimalAX

/-! Fixed-family core atlas. Every face uses the same explicit strict master
providers; additional reverse Dedekind or Satake transport is separate. -/

inductive CoreSpectralFace
  | universalPLSI
  | universalRH
  | universalCayley
  | grandRH
  | globalPLSI
  | globalLocalPLSI
  | allSlopeQQRH
  | cofinalQQRH
  | familyCayley
  | cayleySaturation
  | unitEnergy
  | ahvrpntExhaustion
  | arithmeticGrandRH
  | primeLaguerre
  | weightedL1
  | weightedL2
  | toeplitz
  | circleMoments
  | aaur
  | inverseEnergy
  | hardy
  | gram
  | jensen
  deriving DecidableEq

def CoreSpectralFace.statement (P : UnifiedProviders) : CoreSpectralFace → Prop
  | .universalPLSI => GlobalConservation P.langlands.universalAdapter
  | .universalRH => UNIVERSAL_RH_PLUS P.langlands.universalFamily
  | .universalCayley => UniversalCayleyZeroLoss P.context.cayleyIdentities P.langlands.universalFamily
  | .grandRH => GRAND_RH_PLUS P.context.langlandsFamily
  | .globalPLSI => GlobalConservation P.langlands.globalAdapter
  | .globalLocalPLSI => GLOBAL_LOCAL_PLSI_CONSERVATION P.langlands.globalAdapter P.langlands.localAdapter
  | .allSlopeQQRH => FamilyAllSlopeQQRH P.context.langlandsFamily
  | .cofinalQQRH => FamilyCofinalSlopeQQRH P.context.langlandsFamily
  | .familyCayley => FamilyCayleyZeroLoss P.context.cayleyIdentities P.context.langlandsFamily
  | .cayleySaturation => FamilyCayleySaturation P.context.cayleyIdentities P.context.langlandsFamily
  | .unitEnergy => FamilyCayleyUnitEnergyPreservation P.context.cayleyIdentities P.context.langlandsFamily
  | .ahvrpntExhaustion => AHVRPNTUniversalResolventExhaustion P.langlands.weightedReadout
  | .arithmeticGrandRH => GRAND_RH P.langlands.arithmeticData
  | .primeLaguerre => FiniteArithmeticBound P.langlands.arithmeticData
  | .weightedL1 => AutomorphicWeightedL1 P.langlands.arithmeticData
  | .weightedL2 => AutomorphicWeightedL2 P.langlands.arithmeticData
  | .toeplitz => AutomorphicToeplitz P.langlands.arithmeticData
  | .circleMoments => AutomorphicCircleMoments P.langlands.arithmeticData
  | .aaur => AutomorphicAAUR P.langlands.arithmeticData
  | .inverseEnergy => ∀ D : P.langlands.arithmeticData.Datum, InverseEnergyAt P.langlands.arithmeticData D
  | .hardy => ∀ D : P.langlands.arithmeticData.Datum, HardyApproximationAt P.langlands.arithmeticData D
  | .gram => ∀ D : P.langlands.arithmeticData.Datum, GramClosureAt P.langlands.arithmeticData D
  | .jensen => ∀ D : P.langlands.arithmeticData.Datum, JensenClosureAt P.langlands.arithmeticData D

theorem UNIVERSAL_PLSI_IFF_CORE_SPECTRAL_FACE
    (P : UnifiedProviders) (f : CoreSpectralFace) :
    GlobalConservation P.langlands.universalAdapter ↔ f.statement P := by
  have hU := PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    P.langlands.universalFamily P.langlands.universalAdapter
  have hG := UNIVERSAL_PLSI_IFF_GRAND_RH P.context P.langlands P.grandEmbedding
  have hGlobal := hG.trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      P.context.langlandsFamily P.langlands.globalAdapter).symm
  have hA := hG.trans (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
    P.langlands.arithmeticData P.context.langlandsFamily P.langlands.arithmeticAlignment)
  have hFaces := ARITHMETIC_FACE_ATLAS P.context P.langlands P.grandEmbedding
  have hAtlas := GRAND_RH_ARITHMETIC_ATLAS P.langlands.arithmeticData
    P.langlands.arithmeticEquivalence P.langlands.arithmeticAtlasConditions
  cases f with
  | universalPLSI => exact Iff.rfl
  | universalRH => exact hU
  | universalCayley => exact hU.trans (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss P.context.cayleyIdentities P.langlands.universalFamily)
  | grandRH => exact hG
  | globalPLSI => exact hGlobal
  | globalLocalPLSI => exact hGlobal.trans (GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT P.context.hvr P.context.langlandsFamily P.langlands.satake P.langlands.globalAdapter P.langlands.localAdapter P.langlands.hvrTransport P.langlands.centralCharacterUnitary)
  | allSlopeQQRH => exact hG.trans (GRAND_RH_PLUS_iff_familyAllSlopeQQRH P.context.cayleyIdentities P.context.langlandsFamily)
  | cofinalQQRH => exact hG.trans (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH P.context.cayleyIdentities P.context.langlandsFamily)
  | familyCayley => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleyZeroLoss P.context.cayleyIdentities P.context.langlandsFamily)
  | cayleySaturation => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleySaturation P.context.cayleyIdentities P.context.langlandsFamily)
  | unitEnergy => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation P.context.cayleyIdentities P.context.langlandsFamily)
  | ahvrpntExhaustion => exact hGlobal.trans (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI P.langlands.weightedReadout).symm
  | arithmeticGrandRH => exact hA
  | primeLaguerre => exact hFaces.finite
  | weightedL1 => exact hFaces.weightedL1
  | weightedL2 => exact hFaces.weightedL2
  | toeplitz => exact hFaces.toeplitz
  | circleMoments => exact hFaces.circle
  | aaur => exact hFaces.aaur
  | inverseEnergy => exact hA.trans hAtlas.1
  | hardy => exact hA.trans hAtlas.2.1
  | gram => exact hA.trans hAtlas.2.2.1
  | jensen => exact hA.trans hAtlas.2.2.2.1

theorem UNIFIED_ROOT_IFF_CORE_SPECTRAL_FACE_AND_ARITHMETIC
    (P : UnifiedProviders) (f : CoreSpectralFace) :
    UnifiedRoot P ↔ f.statement P ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (UNIVERSAL_PLSI_IFF_CORE_SPECTRAL_FACE P f).symm

theorem CORE_SPECTRAL_FACES_IFF
    (P : UnifiedProviders) (f g : CoreSpectralFace) :
    f.statement P ↔ g.statement P :=
  (UNIVERSAL_PLSI_IFF_CORE_SPECTRAL_FACE P f).symm.trans
    (UNIVERSAL_PLSI_IFF_CORE_SPECTRAL_FACE P g)

theorem FULL_CLOSURE_OF_CORE_SPECTRAL_FACE
    (P : UnifiedProviders) (X : FullCoverage P) (f : CoreSpectralFace)
    (h : f.statement P)
    (hArithmetic : AffineReflectionRoot P.langlands.universalFamily
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP) :
    UnifiedConsequences P X :=
  SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE P X
    ((UNIFIED_ROOT_IFF_CORE_SPECTRAL_FACE_AND_ARITHMETIC P f).mpr ⟨h, hArithmetic⟩)

theorem UNIFIED_ROOT_IFF_DEDEKIND_AND_ARITHMETIC
    (P : UnifiedProviders) (X : FullCoverage P)
    (R : DedekindForwardRoute P.context.cayleyIdentities X.dedekind P.context.langlandsFamily) :
    UnifiedRoot P ↔ DEDEKIND_RH X.dedekind ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (DEDEKIND_RH_IFF_UNIVERSAL_PLSI P.context P.langlands
      P.grandEmbedding X.dedekind X.dedekindEmbedding R)

theorem UNIFIED_ROOT_IFF_RAMANUJAN_AND_ARITHMETIC
    (P : UnifiedProviders)
    (B : GlobalZeroDominationByLocalSatake P.context.langlandsFamily P.langlands.satake) :
    UnifiedRoot P ↔ RAMANUJAN_GL P.langlands.satake ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (UNIVERSAL_PLSI_IFF_RAMANUJAN_OF_REVERSE_DOMINATION
      P.context P.langlands P.grandEmbedding B).symm

end MasterPackage.LanglandsSpectralReplacement

#print axioms MasterPackage.LanglandsSpectralReplacement.UNIVERSAL_PLSI_IFF_CORE_SPECTRAL_FACE
#print axioms MasterPackage.LanglandsSpectralReplacement.CORE_SPECTRAL_FACES_IFF
#print axioms MasterPackage.LanglandsSpectralReplacement.FULL_CLOSURE_OF_CORE_SPECTRAL_FACE
