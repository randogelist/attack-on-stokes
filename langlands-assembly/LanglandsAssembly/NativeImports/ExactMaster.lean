import LanglandsAssembly.PLSIAxiomaticMaster
import LanglandsAssembly.NativeImports.GrandRH

/-!
# Strict parameterized exact PLSI master

This module reconstructs the exact PLSI/HVR/AHVRPNT/Universal/arithmetic
consequence object with every endpoint object and bridge package explicit.  It
imports no `SoftATier...` module and stores no selected RH-level inhabitant.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic

/-- The endpoint objects over which one strict master package is built. -/
structure ExactMasterContext where
  cayleyIdentities : IdentityPackage
  langlandsFamily : LanglandsFamily
  hvr : HVRPositiveResolvent
  ahvr : PrincipalAHVR
  ahvrpnt : PrincipalAHVRPNT

/-- Every provider, transport, coverage map, and analytic equivalence needed by
the strict master.  No target RH, conservation, Ramanujan, exhaustion, or
finite-arithmetic theorem is stored. -/
structure ExactMasterBridgePackage (C : ExactMasterContext) where
  universalFamily : UniversalCompletedLFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      C.cayleyIdentities C.langlandsFamily universalFamily
  globalAdapter : GlobalPLSIAdapter C.langlandsFamily.nontrivialZero
  universalAdapter : GlobalPLSIAdapter universalFamily.nontrivialZero
  Place : Type
  satake : Place → SatakeDatum
  localAdapter : ∀ v : Place, SatakePLSIAdapter (satake v)
  hvrTransport :
    HVRSatakeCofinalTransport C.hvr C.langlandsFamily satake
  centralCharacterUnitary :
    ∀ v : Place, CentralCharacterUnitary (satake v)
  ahvrpntExtension :
    AHVRPNTFamilyExtension globalAdapter C.ahvr C.ahvrpnt
  weightedReadout : WeightedArithmeticReadout ahvrpntExtension
  arithmeticData : AutomorphicData
  arithmeticAlignment :
    ArithmeticPLSIAlignment arithmeticData C.langlandsFamily
  arithmeticEquivalence : EquivalenceConditions arithmeticData
  arithmeticUniverse : AutomorphicUniverse
  exactAutomorphicCoverage :
    ExactAutomorphicCoverage arithmeticData arithmeticUniverse
  arithmeticAtlasConditions : L2AtlasConditions arithmeticData
  primeLaguerreIdentity : PrimeLaguerreIdentity arithmeticData

/-- Complete proof-carrying consequence record derived from an explicit
Grand-RH-plus proof and one strict master bridge package. -/
structure ExactMasterFormalProperties
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) where
  family : GrandRHFormalProperties C.cayleyIdentities C.langlandsFamily
  universalRHPlus : UNIVERSAL_RH_PLUS M.universalFamily
  universalCayleyZeroLoss :
    UniversalCayleyZeroLoss C.cayleyIdentities M.universalFamily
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
      FamilyCayleyZeroLoss C.cayleyIdentities C.langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCayleySaturation C.cayleyIdentities C.langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCayleyUnitEnergyPreservation
        C.cayleyIdentities C.langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyAllSlopeQQRH C.langlandsFamily) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilyCofinalSlopeQQRH C.langlandsFamily)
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
      GRAND_RH_PLUS C.langlandsFamily ∧ RAMANUJAN_GL M.satake

/-- Generic strict master constructor.  Its sole RH-level input is explicit. -/
theorem EXACT_MASTER_FORMAL_PROPERTIES
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    ExactMasterFormalProperties C M := by
  have hUniversal : UNIVERSAL_RH_PLUS M.universalFamily :=
    _root_.LanglandsAssembly.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
      C.cayleyIdentities M.grandToUniversalTransport hGrand
  have hUniversalLoss :
      UniversalCayleyZeroLoss C.cayleyIdentities M.universalFamily :=
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      C.cayleyIdentities M.universalFamily).1 hUniversal
  have hGlobal : GlobalConservation M.globalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      C.langlandsFamily M.globalAdapter).2 hGrand
  have hUniversalConservation : GlobalConservation M.universalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      M.universalFamily M.universalAdapter).2 hUniversal
  have hRamanujan : RAMANUJAN_GL M.satake :=
    GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      C.hvr C.langlandsFamily M.satake M.hvrTransport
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
      M.arithmeticData C.langlandsFamily M.arithmeticAlignment).1 hGrand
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
      M.arithmeticData C.langlandsFamily M.globalAdapter
      M.arithmeticAlignment M.arithmeticEquivalence
  have hExhaustionFinite :
      AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
        FiniteArithmeticBound M.arithmeticData :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans
      hPLSIFinite
  exact
    { family := GRAND_RH_FORMAL_PROPERTIES C.cayleyIdentities hGrand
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
          C.cayleyIdentities C.langlandsFamily M.globalAdapter
      arithmeticAtlas :=
        GRAND_RH_ARITHMETIC_ATLAS
          M.arithmeticData M.arithmeticEquivalence
          M.arithmeticAtlasConditions
      plsiIffFiniteArithmetic := hPLSIFinite
      ahvrpntIffFiniteArithmetic := hExhaustionFinite
      globalIffGlobalLocal :=
        GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
          C.hvr C.langlandsFamily M.satake M.globalAdapter
          M.localAdapter M.hvrTransport M.centralCharacterUnitary
      globalLocalIffGrandAndRamanujan :=
        _root_.LanglandsAssembly.PoissonLelongTopLevel.GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
          C.langlandsFamily M.satake M.globalAdapter M.localAdapter }

/-- Explicit Grand-RH-plus gives global PLSI conservation through the strict
master. -/
theorem EXACT_MASTER_GLOBAL_CONSERVATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    GlobalConservation M.globalAdapter :=
  (EXACT_MASTER_FORMAL_PROPERTIES C M hGrand).globalConservation

/-- Explicit Grand-RH-plus gives finite prime-Laguerre control through the
strict master. -/
theorem EXACT_MASTER_FINITE_ARITHMETIC_BOUND
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    FiniteArithmeticBound M.arithmeticData :=
  (EXACT_MASTER_FORMAL_PROPERTIES C M hGrand).finiteArithmeticBound

/-- Explicit Grand-RH-plus gives AHVRPNT resolvent exhaustion through the
strict master. -/
theorem EXACT_MASTER_AHVRPNT_EXHAUSTION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout :=
  (EXACT_MASTER_FORMAL_PROPERTIES C M hGrand).ahvrpntExhaustion

/-- Explicit Grand-RH-plus gives the joint global/local PLSI endpoint through
the strict master. -/
theorem EXACT_MASTER_GLOBAL_LOCAL_CONSERVATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter :=
  (EXACT_MASTER_FORMAL_PROPERTIES C M hGrand).globalLocalConservation

end LanglandsAssembly.NativeImports
