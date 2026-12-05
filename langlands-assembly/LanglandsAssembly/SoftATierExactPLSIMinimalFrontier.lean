import LanglandsAssembly.SoftATierExactPLSIReplacementSpine

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIMinimalFrontier

open ATierGrandRHStructural
open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIReplacementSpine

/-!
# Minimal reverse frontier for the exact PLSI master

The exact PLSI master already makes the analytic, arithmetic, Cayley, QQRH,
AHVRPNT, and global-local nodes equivalent to the selected Grand-RH-plus pivot.
Only three reverse interfaces are needed to attach the remaining standalone
nodes:

* Grand-RH-plus -> published TR/CM Dedekind RH;
* Universal-RH-plus -> Grand-RH-plus;
* Ramanujan -> Grand-RH-plus.

This module separates those interfaces.  The core atlas requires no reverse
frontier package.  Each extension closes exactly one independent edge.  No
selected inhabitant of the three reverse conditions is asserted here.
-/

abbrev MasterPackage := ExactMasterBridgePackage
abbrev exactCayley : IdentityPackage := cayleyIdentities
abbrev exactDedekindFamily : DedekindFamily := dedekindFamily
abbrev exactLanglandsFamily : LanglandsFamily := langlandsFamily

/--
The equivalence spine already available from the exact master package, before
any of the three reverse frontier conditions is supplied.
-/
structure CoreEquivalenceAtlas (M : MasterPackage) where
  globalConservationIffGrand :
    GlobalConservation M.globalAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily
  ahvrpntIffGrand :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      GRAND_RH_PLUS exactLanglandsFamily
  arithmeticGrandIffGrand :
    GRAND_RH M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily
  finiteArithmeticIffGrand :
    FiniteArithmeticBound M.arithmeticData ↔
      GRAND_RH_PLUS exactLanglandsFamily
  globalLocalIffGrand :
    GLOBAL_LOCAL_PLSI_CONSERVATION
      M.globalAdapter M.localAdapter ↔
        GRAND_RH_PLUS exactLanglandsFamily
  allSlopeQQRHIffGrand :
    FamilyAllSlopeQQRH exactLanglandsFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  cofinalSlopeQQRHIffGrand :
    FamilyCofinalSlopeQQRH exactLanglandsFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  cayleyZeroLossIffGrand :
    FamilyCayleyZeroLoss exactCayley exactLanglandsFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  cayleySaturationIffGrand :
    FamilyCayleySaturation exactCayley exactLanglandsFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  unitEnergyIffGrand :
    FamilyCayleyUnitEnergyPreservation
      exactCayley exactLanglandsFamily ↔
        GRAND_RH_PLUS exactLanglandsFamily
  inverseEnergyIffGrand :
    (∀ D : M.arithmeticData.Datum,
      InverseEnergyAt M.arithmeticData D) ↔
        GRAND_RH_PLUS exactLanglandsFamily
  hardyApproximationIffGrand :
    (∀ D : M.arithmeticData.Datum,
      HardyApproximationAt M.arithmeticData D) ↔
        GRAND_RH_PLUS exactLanglandsFamily
  gramClosureIffGrand :
    (∀ D : M.arithmeticData.Datum,
      GramClosureAt M.arithmeticData D) ↔
        GRAND_RH_PLUS exactLanglandsFamily
  jensenClosureIffGrand :
    (∀ D : M.arithmeticData.Datum,
      JensenClosureAt M.arithmeticData D) ↔
        GRAND_RH_PLUS exactLanglandsFamily

/-- Construct the reverse-condition-free equivalence core. -/
def coreEquivalenceAtlas (M : MasterPackage) : CoreEquivalenceAtlas M := by
  have hGlobal :
      GlobalConservation M.globalAdapter ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      exactLanglandsFamily M.globalAdapter
  have hAHVRPNT :
      AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans hGlobal
  have hArithmetic :
      GRAND_RH M.arithmeticData ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      M.arithmeticData exactLanglandsFamily M.arithmeticAlignment).symm
  have hFinite :
      FiniteArithmeticBound M.arithmeticData ↔
        GRAND_RH_PLUS exactLanglandsFamily :=
    (GRAND_RH_iff_finiteArithmeticBound
      M.arithmeticData M.arithmeticEquivalence).symm.trans hArithmetic
  have hGlobalLocal :
      GLOBAL_LOCAL_PLSI_CONSERVATION
        M.globalAdapter M.localAdapter ↔
          GRAND_RH_PLUS exactLanglandsFamily :=
    (GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
      exactHVR exactLanglandsFamily M.satake M.globalAdapter
      M.localAdapter M.hvrTransport M.centralCharacterUnitary).symm.trans
        hGlobal
  have hArithmeticAtlas :=
    GRAND_RH_ARITHMETIC_ATLAS
      M.arithmeticData M.arithmeticEquivalence
      M.arithmeticAtlasConditions
  rcases hArithmeticAtlas with
    ⟨hInverse, hHardy, hGram, hJensen, _⟩
  exact
    { globalConservationIffGrand := hGlobal
      ahvrpntIffGrand := hAHVRPNT
      arithmeticGrandIffGrand := hArithmetic
      finiteArithmeticIffGrand := hFinite
      globalLocalIffGrand := hGlobalLocal
      allSlopeQQRHIffGrand :=
        (GRAND_RH_PLUS_iff_familyAllSlopeQQRH
          exactCayley exactLanglandsFamily).symm
      cofinalSlopeQQRHIffGrand :=
        (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH
          exactCayley exactLanglandsFamily).symm
      cayleyZeroLossIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss
          exactCayley exactLanglandsFamily).symm
      cayleySaturationIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleySaturation
          exactCayley exactLanglandsFamily).symm
      unitEnergyIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation
          exactCayley exactLanglandsFamily).symm
      inverseEnergyIffGrand := hInverse.symm.trans hArithmetic
      hardyApproximationIffGrand := hHardy.symm.trans hArithmetic
      gramClosureIffGrand := hGram.symm.trans hArithmetic
      jensenClosureIffGrand := hJensen.symm.trans hArithmetic }

/-- Independent reverse edge from the Grand family back to the TR/CM family. -/
structure DedekindReverseExtension : Prop where
  embedding :
    DedekindSubfamilyEmbedding exactDedekindFamily exactLanglandsFamily

/-- This extension alone closes Dedekind RH ↔ Grand-RH-plus. -/
theorem dedekindRH_iff_grandRHPlus
    (R : DedekindReverseExtension) :
    DEDEKIND_RH exactDedekindFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  (GRAND_RH_PLUS_IFF_DEDEKIND_RH
    exactCayley
    trcmPositiveReductionEndpoint.positiveReduction
    R.embedding).symm

/-- Independent reverse edge from the Universal family to the Grand family. -/
structure UniversalReverseExtension (M : MasterPackage) : Prop where
  embedding :
    GrandSubfamilyEmbedding exactLanglandsFamily M.universalFamily

/-- This extension alone closes Universal-RH-plus ↔ Grand-RH-plus. -/
theorem universalRHPlus_iff_grandRHPlus
    (M : MasterPackage) (R : UniversalReverseExtension M) :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_OF_TRANSPORT_AND_EMBEDDING
    exactCayley M.grandToUniversalTransport R.embedding

/-- Universal PLSI conservation joins the Grand pivot under the same extension. -/
theorem universalConservation_iff_grandRHPlus
    (M : MasterPackage) (R : UniversalReverseExtension M) :
    GlobalConservation M.universalAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    M.universalFamily M.universalAdapter).trans
      (universalRHPlus_iff_grandRHPlus M R)

/-- Independent reverse edge from Ramanujan back to global Grand-RH-plus. -/
structure RamanujanReverseExtension (M : MasterPackage) : Prop where
  domination :
    GlobalZeroDominationByLocalSatake exactLanglandsFamily M.satake

/-- This extension alone closes Grand-RH-plus ↔ Ramanujan. -/
theorem grandRHPlus_iff_ramanujan
    (M : MasterPackage) (R : RamanujanReverseExtension M) :
    GRAND_RH_PLUS exactLanglandsFamily ↔ RAMANUJAN_GL M.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR exactLanglandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GLOBAL_ZERO_DOMINATION
      exactLanglandsFamily M.satake R.domination

/-- Local PLSI conservation joins the Grand pivot under the Ramanujan extension. -/
theorem localConservation_iff_grandRHPlus
    (M : MasterPackage) (R : RamanujanReverseExtension M) :
    LocalConservation M.localAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
    M.satake M.localAdapter).trans
      (grandRHPlus_iff_ramanujan M R).symm

/-- The three independent reverse obligations, bundled only when all are needed. -/
structure FullReverseFrontier (M : MasterPackage) : Prop where
  dedekind : DedekindReverseExtension
  universal : UniversalReverseExtension M
  ramanujan : RamanujanReverseExtension M

/-- Convert the decomposed frontier into the earlier combined interface. -/
def FullReverseFrontier.toReplacementConditions
    {M : MasterPackage} (R : FullReverseFrontier M) :
    ReverseReplacementConditions M where
  dedekindEmbedding := R.dedekind.embedding
  grandEmbedding := R.universal.embedding
  globalZeroDomination := R.ramanujan.domination

/-- Recover the decomposed frontier from the earlier combined interface. -/
def FullReverseFrontier.ofReplacementConditions
    {M : MasterPackage} (R : ReverseReplacementConditions M) :
    FullReverseFrontier M where
  dedekind := ⟨R.dedekindEmbedding⟩
  universal := ⟨R.grandEmbedding⟩
  ramanujan := ⟨R.globalZeroDomination⟩

/-- The decomposition changes organization, not mathematical strength. -/
theorem fullReverseFrontier_iff_replacementConditions
    (M : MasterPackage) :
    FullReverseFrontier M ↔ ReverseReplacementConditions M :=
  ⟨FullReverseFrontier.toReplacementConditions,
    FullReverseFrontier.ofReplacementConditions⟩

/-- The complete atlas, with the reverse frontier separated into three fields. -/
structure DecomposedReplacementAtlas (M : MasterPackage) where
  core : CoreEquivalenceAtlas M
  dedekindIffGrand :
    DEDEKIND_RH exactDedekindFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  universalIffGrand :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily
  universalConservationIffGrand :
    GlobalConservation M.universalAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily
  ramanujanIffGrand :
    RAMANUJAN_GL M.satake ↔
      GRAND_RH_PLUS exactLanglandsFamily
  localConservationIffGrand :
    LocalConservation M.localAdapter ↔
      GRAND_RH_PLUS exactLanglandsFamily

/-- Construct the complete atlas from the three independently visible obligations. -/
def decomposedReplacementAtlas
    (M : MasterPackage) (R : FullReverseFrontier M) :
    DecomposedReplacementAtlas M where
  core := coreEquivalenceAtlas M
  dedekindIffGrand := dedekindRH_iff_grandRHPlus R.dedekind
  universalIffGrand := universalRHPlus_iff_grandRHPlus M R.universal
  universalConservationIffGrand :=
    universalConservation_iff_grandRHPlus M R.universal
  ramanujanIffGrand := (grandRHPlus_iff_ramanujan M R.ramanujan).symm
  localConservationIffGrand :=
    localConservation_iff_grandRHPlus M R.ramanujan

/-- The decomposed frontier reconstructs the existing full replacement atlas. -/
theorem fullReplacementAtlas_of_decomposedFrontier
    (M : MasterPackage) (R : FullReverseFrontier M) :
    ReplacementEquivalenceAtlas M :=
  replacementEquivalenceAtlas M R.toReplacementConditions

end SoftATierExactPLSIMinimalFrontier
end LanglandsAssembly
