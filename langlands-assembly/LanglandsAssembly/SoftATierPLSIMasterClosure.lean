import LanglandsAssembly.PLSIAxiomaticMaster

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierPLSIMasterClosure

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic

/-!
# Soft A-Tier PLSI finite-arithmetic master closure

This module joins the selected PLSI/HVR/AHVRPNT master interfaces to the finite
prime--Laguerre arithmetic criterion.  The selected bridge package contains
only data, adapters, coverage maps, and analytic transfer conditions.  It does
not contain an inhabitant of any RH-level, conservation, Ramanujan, AHVRPNT
exhaustion, or finite-arithmetic proposition.

Three independent anchor routes are admitted:

* selected-family Dedekind RH;
* AHVRPNT universal resolvent exhaustion;
* the finite prime--Laguerre arithmetic bound.

Each route is converted to the same selected `GRAND_RH_PLUS` node and therefore
to the complete formal investigation bundle.  This is Soft A-Tier conditional
architecture, not an unconditional proof claim.
-/

/-- The selected full Universal/Grand/Dedekind equivalence conditions. -/
abbrev conditions := PLSIAxiomatic.selectedConditions

/-- The copied structural Cayley identities carried by those conditions. -/
abbrev cayleyIdentities : IdentityPackage :=
  PotentiallyATierableUniversalClosure.cayleyIdentities

abbrev selectedDedekindFamily : DedekindFamily :=
  conditions.forward.dedekindFamily

abbrev selectedLanglandsFamily : LanglandsFamily :=
  conditions.forward.langlandsFamily

abbrev selectedUniversalFamily : UniversalCompletedLFamily :=
  conditions.forward.universalFamily

/--
Selected interfaces needed to identify the PLSI, AHVRPNT, HVR--Satake, and
finite-arithmetic nodes.  No target proposition is stored as a field.
-/
structure MasterBridgePackage where
  Place : Type
  satake : Place → SatakeDatum
  globalAdapter :
    GlobalPLSIAdapter selectedLanglandsFamily.nontrivialZero
  universalAdapter :
    GlobalPLSIAdapter selectedUniversalFamily.nontrivialZero
  localAdapter : ∀ v : Place, SatakePLSIAdapter (satake v)
  hvrTransport :
    HVRSatakeCofinalTransport
      PLSIAxiomatic.registeredHVR selectedLanglandsFamily satake
  centralUnitary : ∀ v : Place, CentralCharacterUnitary (satake v)
  ahvrExtension :
    AHVRPNTFamilyExtension
      globalAdapter
      PLSIAxiomatic.registeredAHVR
      PLSIAxiomatic.registeredAHVRPNT
  weightedReadout : WeightedArithmeticReadout ahvrExtension
  arithmeticData : AutomorphicData
  arithmeticAlignment :
    ArithmeticPLSIAlignment arithmeticData selectedLanglandsFamily
  arithmeticEquivalence : EquivalenceConditions arithmeticData

/-- Visible potentially A-Tierable master bridge package. -/
axiom masterBridgePackage : MasterBridgePackage

/-- Exact selected projections. -/
abbrev Place : Type := masterBridgePackage.Place

abbrev satakeFamily : Place → SatakeDatum :=
  masterBridgePackage.satake

abbrev globalAdapter :
    GlobalPLSIAdapter selectedLanglandsFamily.nontrivialZero :=
  masterBridgePackage.globalAdapter

abbrev universalAdapter :
    GlobalPLSIAdapter selectedUniversalFamily.nontrivialZero :=
  masterBridgePackage.universalAdapter

abbrev localAdapter : ∀ v : Place, SatakePLSIAdapter (satakeFamily v) :=
  masterBridgePackage.localAdapter

abbrev ahvrExtension :
    AHVRPNTFamilyExtension
      globalAdapter
      PLSIAxiomatic.registeredAHVR
      PLSIAxiomatic.registeredAHVRPNT :=
  masterBridgePackage.ahvrExtension

abbrev weightedReadout : WeightedArithmeticReadout ahvrExtension :=
  masterBridgePackage.weightedReadout

abbrev arithmeticData : AutomorphicData :=
  masterBridgePackage.arithmeticData

/-- The selected PLSI/Cayley/QQRH equivalence atlas. -/
theorem SOFT_A_TIER_PLSI_CAYLEY_QQRH_EQUIVALENCE_ATLAS :
    (GlobalConservation globalAdapter ↔
      FamilyCayleyZeroLoss cayleyIdentities selectedLanglandsFamily) ∧
    (GlobalConservation globalAdapter ↔
      FamilyCayleySaturation cayleyIdentities selectedLanglandsFamily) ∧
    (GlobalConservation globalAdapter ↔
      FamilyCayleyUnitEnergyPreservation
        cayleyIdentities selectedLanglandsFamily) ∧
    (GlobalConservation globalAdapter ↔
      FamilyAllSlopeQQRH selectedLanglandsFamily) ∧
    (GlobalConservation globalAdapter ↔
      FamilyCofinalSlopeQQRH selectedLanglandsFamily) :=
  PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS
    cayleyIdentities selectedLanglandsFamily globalAdapter

/--
The complete selected equivalence atlas.  It asserts equivalence structure but
not the truth of any node.
-/
theorem SOFT_A_TIER_PLSI_FINITE_ARITHMETIC_MASTER_EQUIVALENCE_ATLAS :
    (DEDEKIND_RH selectedDedekindFamily ↔
      UNIVERSAL_RH_PLUS selectedUniversalFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GRAND_RH_PLUS selectedLanglandsFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GlobalConservation universalAdapter) ∧
    (GRAND_RH_PLUS selectedLanglandsFamily ↔
      GlobalConservation globalAdapter) ∧
    (GlobalConservation globalAdapter ↔
      AHVRPNTUniversalResolventExhaustion weightedReadout) ∧
    (AHVRPNTUniversalResolventExhaustion weightedReadout ↔
      GRAND_RH arithmeticData) ∧
    (GRAND_RH arithmeticData ↔
      FiniteArithmeticBound arithmeticData) ∧
    (GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData) ∧
    (GlobalConservation globalAdapter ↔
      GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter) ∧
    (GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter ↔
      GRAND_RH_PLUS selectedLanglandsFamily ∧ RAMANUJAN_GL satakeFamily) := by
  rcases REGISTERED_PLSI_HVR_MASTER_EQUIVALENCE
      satakeFamily globalAdapter universalAdapter localAdapter
      masterBridgePackage.hvrTransport masterBridgePackage.centralUnitary with
    ⟨hDU, hUG, hUC, hGC, hGL, hGR⟩
  have hAG :
      AHVRPNTUniversalResolventExhaustion weightedReadout ↔
        GRAND_RH_PLUS selectedLanglandsFamily :=
    REGISTERED_AHVRPNT_EXHAUSTION_IFF_GRAND_RH
      globalAdapter ahvrExtension weightedReadout
  have hGA :
      GRAND_RH_PLUS selectedLanglandsFamily ↔ GRAND_RH arithmeticData :=
    GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      arithmeticData selectedLanglandsFamily
      masterBridgePackage.arithmeticAlignment
  have hAF :
      GRAND_RH arithmeticData ↔ FiniteArithmeticBound arithmeticData :=
    GRAND_RH_iff_finiteArithmeticBound
      arithmeticData masterBridgePackage.arithmeticEquivalence
  exact ⟨hDU, hUG, hUC, hGC,
    hGC.symm.trans hAG.symm,
    hAG.trans hGA,
    hAF,
    hGC.symm.trans (hGA.trans hAF),
    hGL,
    hGR⟩

/-- Three independent formal anchors for the same selected closure. -/
inductive MasterAnchor : Prop
  | dedekind (h : DEDEKIND_RH selectedDedekindFamily)
  | ahvrpnt (h : AHVRPNTUniversalResolventExhaustion weightedReadout)
  | finiteArithmetic (h : FiniteArithmeticBound arithmeticData)

/-- Every admitted anchor reaches the same selected GrandRH-plus node. -/
theorem grandRHPlus_of_anchor (h : MasterAnchor) :
    GRAND_RH_PLUS selectedLanglandsFamily := by
  cases h with
  | dedekind hDedekind =>
      exact
        PotentiallyATierableUniversalClosure.
          DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS
            conditions.forward hDedekind
  | ahvrpnt hExhaustion =>
      exact
        (REGISTERED_AHVRPNT_EXHAUSTION_IFF_GRAND_RH
          globalAdapter ahvrExtension weightedReadout).1 hExhaustion
  | finiteArithmetic hFinite =>
      have hArithmetic : GRAND_RH arithmeticData :=
        (GRAND_RH_iff_finiteArithmeticBound
          arithmeticData masterBridgePackage.arithmeticEquivalence).2 hFinite
      exact
        (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
          arithmeticData selectedLanglandsFamily
          masterBridgePackage.arithmeticAlignment).2 hArithmetic

/-- Proof-carrying consequence bundle shared by all three anchor routes. -/
structure MasterFormalProperties where
  dedekindRH : DEDEKIND_RH selectedDedekindFamily
  universalRHPlus : UNIVERSAL_RH_PLUS selectedUniversalFamily
  grandRHPlus : GRAND_RH_PLUS selectedLanglandsFamily
  universalConservation : GlobalConservation universalAdapter
  globalConservation : GlobalConservation globalAdapter
  ahvrpntExhaustion :
    AHVRPNTUniversalResolventExhaustion weightedReadout
  arithmeticGrandRH : GRAND_RH arithmeticData
  finiteArithmeticBound : FiniteArithmeticBound arithmeticData
  ramanujan : RAMANUJAN_GL satakeFamily
  localConservation : LocalConservation localAdapter
  globalLocalConservation :
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter
  allSlopeQQRH : FamilyAllSlopeQQRH selectedLanglandsFamily
  cofinalSlopeQQRH : FamilyCofinalSlopeQQRH selectedLanglandsFamily
  cayleyZeroLoss :
    FamilyCayleyZeroLoss cayleyIdentities selectedLanglandsFamily
  cayleySaturation :
    FamilyCayleySaturation cayleyIdentities selectedLanglandsFamily
  cayleyUnitEnergyPreservation :
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities selectedLanglandsFamily

/-- Construct the complete selected consequence object from any anchor route. -/
def formalPropertiesOfAnchor (h : MasterAnchor) : MasterFormalProperties := by
  have hGrand : GRAND_RH_PLUS selectedLanglandsFamily :=
    grandRHPlus_of_anchor h
  have hDedekind : DEDEKIND_RH selectedDedekindFamily :=
    conditions.fullEquivalenceChain.grandRHPlus_iff_dedekindRH.mp hGrand
  have hUniversal : UNIVERSAL_RH_PLUS selectedUniversalFamily :=
    conditions.fullEquivalenceChain.universalRHPlus_iff_grandRHPlus.mpr hGrand
  have hUniversalConservation : GlobalConservation universalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      selectedUniversalFamily universalAdapter).2 hUniversal
  have hGlobal : GlobalConservation globalAdapter :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      selectedLanglandsFamily globalAdapter).2 hGrand
  have hExhaustion : AHVRPNTUniversalResolventExhaustion weightedReadout :=
    (REGISTERED_AHVRPNT_EXHAUSTION_IFF_GRAND_RH
      globalAdapter ahvrExtension weightedReadout).2 hGrand
  have hArithmetic : GRAND_RH arithmeticData :=
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      arithmeticData selectedLanglandsFamily
      masterBridgePackage.arithmeticAlignment).1 hGrand
  have hFinite : FiniteArithmeticBound arithmeticData :=
    (GRAND_RH_iff_finiteArithmeticBound
      arithmeticData masterBridgePackage.arithmeticEquivalence).1 hArithmetic
  have hRamanujan : RAMANUJAN_GL satakeFamily :=
    GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      PLSIAxiomatic.registeredHVR
      selectedLanglandsFamily
      satakeFamily
      masterBridgePackage.hvrTransport
      masterBridgePackage.centralUnitary
      hGrand
  have hLocal : LocalConservation localAdapter :=
    (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
      satakeFamily localAdapter).2 hRamanujan
  have hJoint :
      GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
    (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
      selectedLanglandsFamily satakeFamily globalAdapter localAdapter).2
        ⟨hGrand, hRamanujan⟩
  exact
    { dedekindRH := hDedekind
      universalRHPlus := hUniversal
      grandRHPlus := hGrand
      universalConservation := hUniversalConservation
      globalConservation := hGlobal
      ahvrpntExhaustion := hExhaustion
      arithmeticGrandRH := hArithmetic
      finiteArithmeticBound := hFinite
      ramanujan := hRamanujan
      localConservation := hLocal
      globalLocalConservation := hJoint
      allSlopeQQRH :=
        (GRAND_RH_PLUS_iff_familyAllSlopeQQRH
          cayleyIdentities selectedLanglandsFamily).1 hGrand
      cofinalSlopeQQRH :=
        (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH
          cayleyIdentities selectedLanglandsFamily).1 hGrand
      cayleyZeroLoss :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss
          cayleyIdentities selectedLanglandsFamily).1 hGrand
      cayleySaturation :=
        (GRAND_RH_PLUS_iff_familyCayleySaturation
          cayleyIdentities selectedLanglandsFamily).1 hGrand
      cayleyUnitEnergyPreservation :=
        (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation
          cayleyIdentities selectedLanglandsFamily).1 hGrand }

/-- Selected closure from the Dedekind route. -/
theorem SOFT_A_TIER_MASTER_CLOSURE_OF_DEDEKIND
    (h : DEDEKIND_RH selectedDedekindFamily) :
    MasterFormalProperties :=
  formalPropertiesOfAnchor (.dedekind h)

/-- Selected closure from the AHVRPNT exhaustion route. -/
theorem SOFT_A_TIER_MASTER_CLOSURE_OF_AHVRPNT
    (h : AHVRPNTUniversalResolventExhaustion weightedReadout) :
    MasterFormalProperties :=
  formalPropertiesOfAnchor (.ahvrpnt h)

/-- Selected closure from the finite prime--Laguerre arithmetic route. -/
theorem SOFT_A_TIER_MASTER_CLOSURE_OF_FINITE_ARITHMETIC
    (h : FiniteArithmeticBound arithmeticData) :
    MasterFormalProperties :=
  formalPropertiesOfAnchor (.finiteArithmetic h)

/-- Unified selected Soft A-Tier master closure. -/
theorem SOFT_A_TIER_PLSI_FINITE_ARITHMETIC_MASTER_CLOSURE
    (h : MasterAnchor) : MasterFormalProperties :=
  formalPropertiesOfAnchor h

end SoftATierPLSIMasterClosure
end LanglandsAssembly
