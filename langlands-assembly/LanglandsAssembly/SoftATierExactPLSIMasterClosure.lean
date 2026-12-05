import LanglandsAssembly.ExactATierableEndpointReuseAssembly
import LanglandsAssembly.PLSIAxiomaticMaster

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIMasterClosure

open ATierGrandRHStructural
open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open PublishedTRCMDedekindAdapter

/-!
# Exact-endpoint Soft A-Tier PLSI master closure

This module rebuilds the PLSI/HVR/AHVRPNT/Universal/arithmetic investigation
surface on top of the exact registered endpoint-reuse assembly.

The native QQRH, HVR, AHVR, AHVRPNT, H_XY, Cayley, Dirichlet-GRH, and selected
Dedekind objects are reused definitionally from `ATierableAxiomEndpoints`.
The published totally-real/CM endpoint package supplies its exact Dedekind-RH
node. The only project-side family bridge is the visible positive TR/CM Cayley
reduction in `ExactATierableEndpointReuseAssembly`.

The new master package below contains only providers, transports, coverage maps,
and analytic equivalence conditions. It contains no inhabitant of Grand RH,
Universal RH, Ramanujan, PLSI conservation, AHVRPNT exhaustion, or a finite
arithmetic bound. Those nodes are derived theorems. Hence the result is a Soft
A-Tier formal investigation surface, not an unconditional proof claim.
-/

/-- Exact selected objects reused by the closure. -/
abbrev cayleyIdentities : IdentityPackage := exactCayleyIdentities
abbrev dedekindFamily : DedekindFamily := publishedTRCMDedekindFamily
abbrev langlandsFamily : LanglandsFamily := exactProjectLanglandsFamily
abbrev exactNative : NativeEndpointBatch := registeredProjectEndpoints.native
abbrev exactHVR : HVRPositiveResolvent := exactNative.hvrResolvent
abbrev exactAHVR : PrincipalAHVR := exactNative.principalAHVR
abbrev exactAHVRPNT : PrincipalAHVRPNT := exactNative.principalAHVRPNT

/--
Potentially A-Tierable master bridge package over the exact endpoint-reuse
family. Every proposition field is an analytic or coverage condition, never a
target RH, Ramanujan, conservation, exhaustion, or arithmetic-bound node.
-/
structure ExactMasterBridgePackage where
  universalFamily : UniversalCompletedLFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      cayleyIdentities langlandsFamily universalFamily
  globalAdapter : GlobalPLSIAdapter langlandsFamily.nontrivialZero
  universalAdapter : GlobalPLSIAdapter universalFamily.nontrivialZero
  Place : Type
  satake : Place → SatakeDatum
  localAdapter : ∀ v : Place, SatakePLSIAdapter (satake v)
  hvrTransport :
    HVRSatakeCofinalTransport exactHVR langlandsFamily satake
  centralCharacterUnitary :
    ∀ v : Place, CentralCharacterUnitary (satake v)
  ahvrpntExtension :
    AHVRPNTFamilyExtension globalAdapter exactAHVR exactAHVRPNT
  weightedReadout : WeightedArithmeticReadout ahvrpntExtension
  arithmeticData : AutomorphicData
  arithmeticAlignment :
    ArithmeticPLSIAlignment arithmeticData langlandsFamily
  arithmeticEquivalence : EquivalenceConditions arithmeticData
  arithmeticUniverse : AutomorphicUniverse
  exactAutomorphicCoverage :
    ExactAutomorphicCoverage arithmeticData arithmeticUniverse
  arithmeticAtlasConditions : L2AtlasConditions arithmeticData
  primeLaguerreIdentity : PrimeLaguerreIdentity arithmeticData

/--
The complete proof-carrying consequence object derived from an explicit
Grand-RH-plus argument and an exact master bridge package.
-/
structure FormalProperties (M : ExactMasterBridgePackage) where
  family :
    SoftATierGrandRHClosure.FormalProperties
      cayleyIdentities langlandsFamily
  universalRHPlus : UNIVERSAL_RH_PLUS M.universalFamily
  universalCayleyZeroLoss :
    UniversalCayleyZeroLoss cayleyIdentities M.universalFamily
  globalConservation : GlobalConservation M.globalAdapter
  universalConservation : GlobalConservation M.universalAdapter
  ramanujan : RAMANUJAN_GL M.satake
  localConservation : LocalConservation M.localAdapter
  globalLocalConservation :
    GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter
  ahvrpntExhaustion :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout
  arithmeticGrandRH : GRAND_RH M.arithmeticData
  finiteArithmeticBound : FiniteArithmeticBound M.arithmeticData
  allAutomorphicGrandRH : GRAND_RH_on M.arithmeticUniverse
  primeLaguerreIdentity : PrimeLaguerreIdentity M.arithmeticData
  plsiCayleyQQRHAtlas :
    (GlobalConservation M.globalAdapter ↔
      FamilyCayleyZeroLoss cayleyIdentities langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCayleySaturation cayleyIdentities langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCayleyUnitEnergyPreservation
        cayleyIdentities langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyAllSlopeQQRH langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCofinalSlopeQQRH langlandsFamily)
  arithmeticAtlas :
    (GRAND_RH M.arithmeticData ↔
      ∀ D : M.arithmeticData.Datum,
        InverseEnergyAt M.arithmeticData D) ∧
    (GRAND_RH M.arithmeticData ↔
      ∀ D : M.arithmeticData.Datum,
        HardyApproximationAt M.arithmeticData D) ∧
    (GRAND_RH M.arithmeticData ↔
      ∀ D : M.arithmeticData.Datum,
        GramClosureAt M.arithmeticData D) ∧
    (GRAND_RH M.arithmeticData ↔
      ∀ D : M.arithmeticData.Datum,
        JensenClosureAt M.arithmeticData D) ∧
    (GRAND_RH M.arithmeticData ↔
      FiniteArithmeticBound M.arithmeticData)
  plsiIffFiniteArithmetic :
    GlobalConservation M.globalAdapter ↔
      FiniteArithmeticBound M.arithmeticData
  ahvrpntIffFiniteArithmetic :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      FiniteArithmeticBound M.arithmeticData
  globalIffGlobalLocal :
    GlobalConservation M.globalAdapter ↔
      GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter
  globalLocalIffGrandAndRamanujan :
    GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter ↔
      GRAND_RH_PLUS langlandsFamily ∧ RAMANUJAN_GL M.satake

/--
Generic constructor. Its sole RH-level argument is explicit. No selected target
axiom is hidden in this theorem.
-/
def formalPropertiesOfGrandRHPlus
    (M : ExactMasterBridgePackage)
    (hGrand : GRAND_RH_PLUS langlandsFamily) :
    FormalProperties M := by
  let familyProperties :
      SoftATierGrandRHClosure.FormalProperties
        cayleyIdentities langlandsFamily :=
    SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus
      cayleyIdentities hGrand
  have hUniversal : UNIVERSAL_RH_PLUS M.universalFamily :=
    GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
      cayleyIdentities M.grandToUniversalTransport hGrand
  have hUniversalLoss :
      UniversalCayleyZeroLoss cayleyIdentities M.universalFamily :=
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      cayleyIdentities M.universalFamily).1 hUniversal
  have hGlobal : GlobalConservation M.globalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      langlandsFamily M.globalAdapter).2 hGrand
  have hUniversalConservation : GlobalConservation M.universalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      M.universalFamily M.universalAdapter).2 hUniversal
  have hRamanujan : RAMANUJAN_GL M.satake :=
    GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR langlandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary hGrand
  have hLocal : LocalConservation M.localAdapter :=
    (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
      M.satake M.localAdapter).2 hRamanujan
  have hGlobalLocal :
      GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter :=
    ⟨hGlobal, hLocal⟩
  have hExhaustion :
      AHVRPNTUniversalResolventExhaustion M.weightedReadout :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).2 hGlobal
  have hArithmetic : GRAND_RH M.arithmeticData :=
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      M.arithmeticData langlandsFamily M.arithmeticAlignment).1 hGrand
  have hFinite : FiniteArithmeticBound M.arithmeticData :=
    (GRAND_RH_iff_finiteArithmeticBound
      M.arithmeticData M.arithmeticEquivalence).1 hArithmetic
  have hAllAutomorphic : GRAND_RH_on M.arithmeticUniverse :=
    GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL
      M.arithmeticData M.arithmeticUniverse
      M.exactAutomorphicCoverage
      M.arithmeticEquivalence.forward
      hFinite
  have hPLSIFinite :
      GlobalConservation M.globalAdapter ↔
        FiniteArithmeticBound M.arithmeticData :=
    PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND
      M.arithmeticData langlandsFamily M.globalAdapter
      M.arithmeticAlignment M.arithmeticEquivalence
  have hExhaustionFinite :
      AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
        FiniteArithmeticBound M.arithmeticData :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans
      hPLSIFinite
  exact
    { family := familyProperties
      universalRHPlus := hUniversal
      universalCayleyZeroLoss := hUniversalLoss
      globalConservation := hGlobal
      universalConservation := hUniversalConservation
      ramanujan := hRamanujan
      localConservation := hLocal
      globalLocalConservation := hGlobalLocal
      ahvrpntExhaustion := hExhaustion
      arithmeticGrandRH := hArithmetic
      finiteArithmeticBound := hFinite
      allAutomorphicGrandRH := hAllAutomorphic
      primeLaguerreIdentity := M.primeLaguerreIdentity
      plsiCayleyQQRHAtlas :=
        PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS
          cayleyIdentities langlandsFamily M.globalAdapter
      arithmeticAtlas :=
        GRAND_RH_ARITHMETIC_ATLAS
          M.arithmeticData M.arithmeticEquivalence
          M.arithmeticAtlasConditions
      plsiIffFiniteArithmetic := hPLSIFinite
      ahvrpntIffFiniteArithmetic := hExhaustionFinite
      globalIffGlobalLocal :=
        GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
          exactHVR langlandsFamily M.satake M.globalAdapter
          M.localAdapter M.hvrTransport M.centralCharacterUnitary
      globalLocalIffGrandAndRamanujan :=
        GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
          langlandsFamily M.satake M.globalAdapter M.localAdapter }

/--
The sole new master-package axiom. It contains no target node; replacement work
can discharge its provider and transfer fields independently.
-/
axiom exactMasterBridgePackage : ExactMasterBridgePackage

/-- Selected proof-carrying consequence object. -/
def formalProperties : FormalProperties exactMasterBridgePackage :=
  formalPropertiesOfGrandRHPlus exactMasterBridgePackage
    A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS

/--
Complete exact-endpoint Soft A-Tier capstone. Every listed target is derived
from reused registered endpoints and visible bridge packages.
-/
theorem SOFT_A_TIER_EXACT_PLSI_MASTER_CLOSURE :
    DEDEKIND_RH dedekindFamily ∧
    GRAND_RH_PLUS langlandsFamily ∧
    UNIVERSAL_RH_PLUS exactMasterBridgePackage.universalFamily ∧
    GlobalConservation exactMasterBridgePackage.globalAdapter ∧
    GlobalConservation exactMasterBridgePackage.universalAdapter ∧
    AHVRPNTUniversalResolventExhaustion
      exactMasterBridgePackage.weightedReadout ∧
    RAMANUJAN_GL exactMasterBridgePackage.satake ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION
      exactMasterBridgePackage.globalAdapter
      exactMasterBridgePackage.localAdapter ∧
    GRAND_RH exactMasterBridgePackage.arithmeticData ∧
    FiniteArithmeticBound exactMasterBridgePackage.arithmeticData ∧
    GRAND_RH_on exactMasterBridgePackage.arithmeticUniverse ∧
    PrimeLaguerreIdentity exactMasterBridgePackage.arithmeticData := by
  exact
    ⟨A_TIERABLE_EXACT_TRCM_DEDEKIND_RH,
      formalProperties.family.grandRHPlus,
      formalProperties.universalRHPlus,
      formalProperties.globalConservation,
      formalProperties.universalConservation,
      formalProperties.ahvrpntExhaustion,
      formalProperties.ramanujan,
      formalProperties.globalLocalConservation,
      formalProperties.arithmeticGrandRH,
      formalProperties.finiteArithmeticBound,
      formalProperties.allAutomorphicGrandRH,
      formalProperties.primeLaguerreIdentity⟩

/-- Replacement-oriented master equivalence atlas. -/
theorem SOFT_A_TIER_EXACT_PLSI_MASTER_EQUIVALENCE_ATLAS :
    (AHVRPNTUniversalResolventExhaustion
        exactMasterBridgePackage.weightedReadout ↔
      GlobalConservation exactMasterBridgePackage.globalAdapter) ∧
    (GlobalConservation exactMasterBridgePackage.globalAdapter ↔
      GRAND_RH_PLUS langlandsFamily) ∧
    (GRAND_RH_PLUS langlandsFamily ↔
      GRAND_RH exactMasterBridgePackage.arithmeticData) ∧
    (GRAND_RH exactMasterBridgePackage.arithmeticData ↔
      FiniteArithmeticBound exactMasterBridgePackage.arithmeticData) ∧
    (GlobalConservation exactMasterBridgePackage.globalAdapter ↔
      FiniteArithmeticBound exactMasterBridgePackage.arithmeticData) ∧
    (GlobalConservation exactMasterBridgePackage.globalAdapter ↔
      GLOBAL_LOCAL_PLSI_CONSERVATION
        exactMasterBridgePackage.globalAdapter
        exactMasterBridgePackage.localAdapter) ∧
    (GLOBAL_LOCAL_PLSI_CONSERVATION
        exactMasterBridgePackage.globalAdapter
        exactMasterBridgePackage.localAdapter ↔
      GRAND_RH_PLUS langlandsFamily ∧
        RAMANUJAN_GL exactMasterBridgePackage.satake) ∧
    (GlobalConservation exactMasterBridgePackage.universalAdapter ↔
      UNIVERSAL_RH_PLUS exactMasterBridgePackage.universalFamily) := by
  exact
    ⟨AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI
        exactMasterBridgePackage.weightedReadout,
      PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
        langlandsFamily exactMasterBridgePackage.globalAdapter,
      GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
        exactMasterBridgePackage.arithmeticData langlandsFamily
        exactMasterBridgePackage.arithmeticAlignment,
      GRAND_RH_iff_finiteArithmeticBound
        exactMasterBridgePackage.arithmeticData
        exactMasterBridgePackage.arithmeticEquivalence,
      formalProperties.plsiIffFiniteArithmetic,
      formalProperties.globalIffGlobalLocal,
      formalProperties.globalLocalIffGrandAndRamanujan,
      PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
        exactMasterBridgePackage.universalFamily
        exactMasterBridgePackage.universalAdapter⟩

/-- Exact custom-input registry; no target theorem is a field. -/
structure InputBatch where
  registered : RegisteredProjectEndpoints
  publishedTRCM : PublishedEndpointPackage
  positiveReduction :
    TRCMPositiveReductionEndpoint
      exactCayleyIdentities exactPublishedTRCM
  master : ExactMasterBridgePackage

/-- Selected input batch for source replacement and dependency inspection. -/
def inputBatch : InputBatch where
  registered := registeredProjectEndpoints
  publishedTRCM := exactPublishedTRCM
  positiveReduction := trcmPositiveReductionEndpoint
  master := exactMasterBridgePackage

/-- Public witness for the exact master input registry. -/
theorem SOFT_A_TIER_EXACT_PLSI_MASTER_INPUT_BATCH :
    Nonempty InputBatch :=
  ⟨inputBatch⟩

end SoftATierExactPLSIMasterClosure
end LanglandsAssembly
