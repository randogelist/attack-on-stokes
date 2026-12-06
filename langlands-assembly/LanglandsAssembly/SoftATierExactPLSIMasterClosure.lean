import LanglandsAssembly.ExactATierableEndpointReuseAssembly
import LanglandsAssembly.NativeImports.ExactMaster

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
# Legacy selected exact PLSI master compatibility surface

The fully parameterized constructor now lives in `NativeImports.ExactMaster`.
This module retains only the selected endpoint context, the historical selected
bridge-package axiom, the selected capstones, and the input-batch registry.
-/

/-- Exact selected objects reused by the historical wrapper. -/
abbrev cayleyIdentities : IdentityPackage := exactCayleyIdentities
abbrev dedekindFamily : DedekindFamily := publishedTRCMDedekindFamily
abbrev langlandsFamily : LanglandsFamily := exactProjectLanglandsFamily
abbrev exactNative : NativeEndpointBatch := registeredProjectEndpoints.native
abbrev exactHVR : HVRPositiveResolvent := exactNative.hvrResolvent
abbrev exactAHVR : PrincipalAHVR := exactNative.principalAHVR
abbrev exactAHVRPNT : PrincipalAHVRPNT := exactNative.principalAHVRPNT

/-- The selected strict master context. -/
def exactMasterContext : NativeImports.ExactMasterContext where
  cayleyIdentities := cayleyIdentities
  langlandsFamily := langlandsFamily
  hvr := exactHVR
  ahvr := exactAHVR
  ahvrpnt := exactAHVRPNT

/-- Compatibility alias for the strict parameterized bridge package. -/
abbrev ExactMasterBridgePackage :=
  NativeImports.ExactMasterBridgePackage exactMasterContext

/-- Compatibility alias for the strict proof-carrying consequence record. -/
abbrev FormalProperties (M : ExactMasterBridgePackage) :=
  NativeImports.ExactMasterFormalProperties exactMasterContext M

/-- Compatibility constructor routed through the strict implementation. -/
def formalPropertiesOfGrandRHPlus
    (M : ExactMasterBridgePackage)
    (hGrand : GRAND_RH_PLUS langlandsFamily) :
    FormalProperties M :=
  NativeImports.EXACT_MASTER_FORMAL_PROPERTIES
    exactMasterContext M hGrand

/-- Historical selected master bridge package. It contains provider and
transport fields but no RH-level target theorem. -/
axiom exactMasterBridgePackage : ExactMasterBridgePackage

/-- Selected proof-carrying consequence object. -/
def formalProperties : FormalProperties exactMasterBridgePackage :=
  formalPropertiesOfGrandRHPlus exactMasterBridgePackage
    A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS

/-- Historical exact-endpoint Soft-A capstone. -/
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
    PrimeLaguerreIdentity exactMasterBridgePackage.arithmeticData :=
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

/-- Historical replacement-oriented master equivalence atlas. -/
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
      UNIVERSAL_RH_PLUS exactMasterBridgePackage.universalFamily) :=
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
