import LanglandsAssembly.SoftATierExactPLSIMasterClosure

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

/-!
# Minimal reverse frontier for the exact PLSI master

The exact PLSI master already makes the analytic, arithmetic, Cayley, QQRH,
AHVRPNT, and global-local nodes equivalent to the selected Grand-RH-plus pivot.
Only three reverse interfaces are needed to attach the remaining standalone
nodes:

* Grand-RH-plus -> published TR/CM Dedekind RH;
* Universal-RH-plus -> Grand-RH-plus;
* Ramanujan -> Grand-RH-plus.

This module separates those interfaces. The core atlas requires no reverse
frontier package. Each extension closes exactly one independent edge. Provider
and embedding objects live in `Type`; only pointwise logical conditions live in
`Prop`. No selected inhabitant of the three reverse conditions is asserted.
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
structure DedekindReverseExtension where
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
structure UniversalReverseExtension (M : MasterPackage) where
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

/--
Concrete local-to-global reverse condition. Every global displacement from the
critical line is bounded by the real displacement of a genuine selected local
Euler-factor zero.
-/
structure GlobalZeroDominationByLocalSatake
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) : Prop where
  dominate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        ∃ v : V, ∃ z : ℂ,
          satakeEulerFactor (S v) z = 0 ∧
          |ρ.re - (1 : ℝ) / 2| ≤ |z.re|

/-- Ramanujan forces Grand-RH-plus under the concrete reverse zero domination. -/
theorem ramanujanGL_to_grandRHPlus_of_globalZeroDomination
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (B : GlobalZeroDominationByLocalSatake F S)
    (hRamanujan : RAMANUJAN_GL S) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  obtain ⟨v, z, hz, hdom⟩ := B.dominate D ρ hρ
  have hzline : z.re = 0 :=
    (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN (S v)).2
      (hRamanujan v) z hz
  have habs : |ρ.re - (1 : ℝ) / 2| = 0 := by
    apply le_antisymm
    · simpa [hzline] using hdom
    · exact abs_nonneg _
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Independent reverse edge from Ramanujan back to global Grand-RH-plus. -/
structure RamanujanReverseExtension (M : MasterPackage) where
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
  · exact ramanujanGL_to_grandRHPlus_of_globalZeroDomination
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
structure FullReverseFrontier (M : MasterPackage) where
  dedekind : DedekindReverseExtension
  universal : UniversalReverseExtension M
  ramanujan : RamanujanReverseExtension M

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

/-- Any normalized endpoint may serve as a replacement anchor. -/
inductive ReplacementAnchor (M : MasterPackage) : Type
  | dedekind (h : DEDEKIND_RH exactDedekindFamily)
  | universal (h : UNIVERSAL_RH_PLUS M.universalFamily)
  | universalConservation (h : GlobalConservation M.universalAdapter)
  | globalConservation (h : GlobalConservation M.globalAdapter)
  | ahvrpnt (h : AHVRPNTUniversalResolventExhaustion M.weightedReadout)
  | arithmeticGrandRH (h : GRAND_RH M.arithmeticData)
  | finiteArithmetic (h : FiniteArithmeticBound M.arithmeticData)
  | ramanujan (h : RAMANUJAN_GL M.satake)
  | localConservation (h : LocalConservation M.localAdapter)
  | globalLocal
      (h : GLOBAL_LOCAL_PLSI_CONSERVATION M.globalAdapter M.localAdapter)
  | allSlopeQQRH (h : FamilyAllSlopeQQRH exactLanglandsFamily)
  | cofinalSlopeQQRH (h : FamilyCofinalSlopeQQRH exactLanglandsFamily)
  | cayleyZeroLoss
      (h : FamilyCayleyZeroLoss exactCayley exactLanglandsFamily)
  | cayleySaturation
      (h : FamilyCayleySaturation exactCayley exactLanglandsFamily)
  | unitEnergy
      (h : FamilyCayleyUnitEnergyPreservation
        exactCayley exactLanglandsFamily)
  | inverseEnergy
      (h : ∀ D : M.arithmeticData.Datum,
        InverseEnergyAt M.arithmeticData D)
  | hardyApproximation
      (h : ∀ D : M.arithmeticData.Datum,
        HardyApproximationAt M.arithmeticData D)
  | gramClosure
      (h : ∀ D : M.arithmeticData.Datum,
        GramClosureAt M.arithmeticData D)
  | jensenClosure
      (h : ∀ D : M.arithmeticData.Datum,
        JensenClosureAt M.arithmeticData D)

/-- Normalize any replacement anchor to the selected Grand-RH-plus pivot. -/
def grandRHPlusOfAnchor
    (M : MasterPackage) (R : FullReverseFrontier M)
    (h : ReplacementAnchor M) :
    GRAND_RH_PLUS exactLanglandsFamily := by
  let E : DecomposedReplacementAtlas M := decomposedReplacementAtlas M R
  cases h with
  | dedekind h => exact E.dedekindIffGrand.mp h
  | universal h => exact E.universalIffGrand.mp h
  | universalConservation h =>
      exact E.universalConservationIffGrand.mp h
  | globalConservation h => exact E.core.globalConservationIffGrand.mp h
  | ahvrpnt h => exact E.core.ahvrpntIffGrand.mp h
  | arithmeticGrandRH h => exact E.core.arithmeticGrandIffGrand.mp h
  | finiteArithmetic h => exact E.core.finiteArithmeticIffGrand.mp h
  | ramanujan h => exact E.ramanujanIffGrand.mp h
  | localConservation h => exact E.localConservationIffGrand.mp h
  | globalLocal h => exact E.core.globalLocalIffGrand.mp h
  | allSlopeQQRH h => exact E.core.allSlopeQQRHIffGrand.mp h
  | cofinalSlopeQQRH h => exact E.core.cofinalSlopeQQRHIffGrand.mp h
  | cayleyZeroLoss h => exact E.core.cayleyZeroLossIffGrand.mp h
  | cayleySaturation h => exact E.core.cayleySaturationIffGrand.mp h
  | unitEnergy h => exact E.core.unitEnergyIffGrand.mp h
  | inverseEnergy h => exact E.core.inverseEnergyIffGrand.mp h
  | hardyApproximation h => exact E.core.hardyApproximationIffGrand.mp h
  | gramClosure h => exact E.core.gramClosureIffGrand.mp h
  | jensenClosure h => exact E.core.jensenClosureIffGrand.mp h

/-- Reconstruct the complete proof-carrying exact master from any anchor. -/
def formalPropertiesOfAnchor
    (M : MasterPackage) (R : FullReverseFrontier M)
    (h : ReplacementAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus
    M (grandRHPlusOfAnchor M R h)

/-- The selected exact master already exposes the reverse-condition-free core. -/
def selectedCoreEquivalenceAtlas :
    CoreEquivalenceAtlas exactMasterBridgePackage :=
  coreEquivalenceAtlas exactMasterBridgePackage

/-- Public witness for the selected core, without asserting a reverse frontier. -/
theorem SOFT_A_TIER_EXACT_PLSI_MINIMAL_FRONTIER_CORE :
    Nonempty (CoreEquivalenceAtlas exactMasterBridgePackage) :=
  ⟨selectedCoreEquivalenceAtlas⟩

end SoftATierExactPLSIMinimalFrontier
end LanglandsAssembly
