import MasterPackage.LanglandsSpectralReplacement_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsSpectralContext

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open GrandRHArithmeticSkeleton GrandRHAxiomTransport
open GrandRHFourierClosure GrandRHNativeCircle GrandRHNativeDensity GrandRHNativeAAUR
open LanglandsIntegration LanglandsArithmeticFaces LanglandsSpectralReplacement

/-! Detach the 23-face equivalence from the old exact enumeration and
interpolation packet. Only the original strict spectral context is required. -/

def statementAt (C : ExactMasterContext) (M : ExactMasterBridgePackage C) : CoreSpectralFace → Prop
  | .universalPLSI => GlobalConservation M.universalAdapter
  | .universalRH => UNIVERSAL_RH_PLUS M.universalFamily
  | .universalCayley => UniversalCayleyZeroLoss C.cayleyIdentities M.universalFamily
  | .grandRH => GRAND_RH_PLUS C.langlandsFamily
  | .globalPLSI => GlobalConservation M.globalAdapter
  | .globalLocalPLSI => GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter
  | .allSlopeQQRH => FamilyAllSlopeQQRH C.langlandsFamily
  | .cofinalQQRH => FamilyCofinalSlopeQQRH C.langlandsFamily
  | .familyCayley => FamilyCayleyZeroLoss C.cayleyIdentities C.langlandsFamily
  | .cayleySaturation => FamilyCayleySaturation C.cayleyIdentities C.langlandsFamily
  | .unitEnergy => FamilyCayleyUnitEnergyPreservation C.cayleyIdentities C.langlandsFamily
  | .ahvrpntExhaustion => AHVRPNTUniversalResolventExhaustion M.weightedReadout
  | .arithmeticGrandRH => GRAND_RH M.arithmeticData
  | .primeLaguerre => FiniteArithmeticBound M.arithmeticData
  | .weightedL1 => AutomorphicWeightedL1 M.arithmeticData
  | .weightedL2 => AutomorphicWeightedL2 M.arithmeticData
  | .toeplitz => AutomorphicToeplitz M.arithmeticData
  | .circleMoments => AutomorphicCircleMoments M.arithmeticData
  | .aaur => AutomorphicAAUR M.arithmeticData
  | .inverseEnergy => ∀ D : M.arithmeticData.Datum, InverseEnergyAt M.arithmeticData D
  | .hardy => ∀ D : M.arithmeticData.Datum, HardyApproximationAt M.arithmeticData D
  | .gram => ∀ D : M.arithmeticData.Datum, GramClosureAt M.arithmeticData D
  | .jensen => ∀ D : M.arithmeticData.Datum, JensenClosureAt M.arithmeticData D

theorem UNIVERSAL_PLSI_IFF_FACE_AT
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (f : CoreSpectralFace) :
    GlobalConservation M.universalAdapter ↔ statementAt C M f := by
  have hU := PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    M.universalFamily M.universalAdapter
  have hG := UNIVERSAL_PLSI_IFF_GRAND_RH C M E
  have hGlobal := hG.trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      C.langlandsFamily M.globalAdapter).symm
  have hA := hG.trans (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
    M.arithmeticData C.langlandsFamily M.arithmeticAlignment)
  have hFaces := ARITHMETIC_FACE_ATLAS C M E
  have hAtlas := GRAND_RH_ARITHMETIC_ATLAS M.arithmeticData
    M.arithmeticEquivalence M.arithmeticAtlasConditions
  cases f with
  | universalPLSI => exact Iff.rfl
  | universalRH => exact hU
  | universalCayley => exact hU.trans (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss C.cayleyIdentities M.universalFamily)
  | grandRH => exact hG
  | globalPLSI => exact hGlobal
  | globalLocalPLSI => exact hGlobal.trans (GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT C.hvr C.langlandsFamily M.satake M.globalAdapter M.localAdapter M.hvrTransport M.centralCharacterUnitary)
  | allSlopeQQRH => exact hG.trans (GRAND_RH_PLUS_iff_familyAllSlopeQQRH C.cayleyIdentities C.langlandsFamily)
  | cofinalQQRH => exact hG.trans (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH C.cayleyIdentities C.langlandsFamily)
  | familyCayley => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleyZeroLoss C.cayleyIdentities C.langlandsFamily)
  | cayleySaturation => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleySaturation C.cayleyIdentities C.langlandsFamily)
  | unitEnergy => exact hG.trans (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation C.cayleyIdentities C.langlandsFamily)
  | ahvrpntExhaustion => exact hGlobal.trans (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).symm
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


theorem FACE_AT_IFF_FACE_AT
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (f g : CoreSpectralFace) :
    statementAt C M f ↔ statementAt C M g :=
  (UNIVERSAL_PLSI_IFF_FACE_AT C M E f).symm.trans
    (UNIVERSAL_PLSI_IFF_FACE_AT C M E g)

end MasterPackage.LanglandsSpectralContext

#print axioms MasterPackage.LanglandsSpectralContext.UNIVERSAL_PLSI_IFF_FACE_AT
#print axioms MasterPackage.LanglandsSpectralContext.FACE_AT_IFF_FACE_AT
