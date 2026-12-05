import LanglandsAssembly.SoftATierExactPLSIMasterClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIReplacementSpine

open ATierGrandRHStructural
open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure

/-!
# Exact PLSI replacement spine

The exact-endpoint master already provides the forward directions

* published TR/CM Dedekind RH -> GrandRH-plus;
* GrandRH-plus -> Universal-RH-plus;
* GrandRH-plus -> HVR-Satake Ramanujan.

This module isolates three concrete reverse interfaces:

* an exact zero-preserving embedding of the published TR/CM Dedekind family
  into the selected Langlands family;
* an exact zero-preserving embedding of the selected Langlands family into the
  selected universal completed-L family;
* domination of every global zero displacement by a genuine selected local
  Satake Euler-factor zero displacement.

Under those three interfaces, every major node of the current master becomes
an equivalent replacement endpoint. No inhabitant of a target RH,
conservation, Ramanujan, AHVRPNT-exhaustion, or finite-arithmetic proposition is
stored in the reverse-condition package.
-/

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

/-- Local Ramanujan forces global GrandRH-plus under the concrete reverse
zero-domination condition. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GLOBAL_ZERO_DOMINATION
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

/--
The three reverse interfaces required to turn the current forward master into a
full replacement spine.
-/
structure ReverseReplacementConditions
    (M : ExactMasterBridgePackage) : Prop where
  dedekindEmbedding :
    DedekindSubfamilyEmbedding dedekindFamily langlandsFamily
  grandEmbedding :
    GrandSubfamilyEmbedding langlandsFamily M.universalFamily
  globalZeroDomination :
    GlobalZeroDominationByLocalSatake langlandsFamily M.satake

/-- The published TR/CM node and selected GrandRH-plus node become equivalent. -/
theorem DEDEKIND_RH_IFF_GRAND_RH_PLUS
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    DEDEKIND_RH dedekindFamily ↔ GRAND_RH_PLUS langlandsFamily :=
  (GRAND_RH_PLUS_IFF_DEDEKIND_RH
    cayleyIdentities
    trcmPositiveReductionEndpoint.positiveReduction
    R.dedekindEmbedding).symm

/-- Universal-RH-plus and selected GrandRH-plus become equivalent. -/
theorem UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS langlandsFamily :=
  UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_OF_TRANSPORT_AND_EMBEDDING
    cayleyIdentities M.grandToUniversalTransport R.grandEmbedding

/-- HVR-Satake transport gives the forward direction and the concrete local
zero domination gives the reverse direction. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR langlandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GLOBAL_ZERO_DOMINATION
      langlandsFamily M.satake R.globalZeroDomination

/-- Every major endpoint is normalized to the selected GrandRH-plus node. -/
structure ReplacementEquivalenceAtlas
    (M : ExactMasterBridgePackage) where
  dedekindIffGrand :
    DEDEKIND_RH dedekindFamily ↔ GRAND_RH_PLUS langlandsFamily
  universalIffGrand :
    UNIVERSAL_RH_PLUS M.universalFamily ↔
      GRAND_RH_PLUS langlandsFamily
  universalConservationIffGrand :
    GlobalConservation M.universalAdapter ↔
      GRAND_RH_PLUS langlandsFamily
  globalConservationIffGrand :
    GlobalConservation M.globalAdapter ↔
      GRAND_RH_PLUS langlandsFamily
  ahvrpntIffGrand :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      GRAND_RH_PLUS langlandsFamily
  arithmeticGrandIffGrand :
    GRAND_RH M.arithmeticData ↔ GRAND_RH_PLUS langlandsFamily
  finiteArithmeticIffGrand :
    FiniteArithmeticBound M.arithmeticData ↔
      GRAND_RH_PLUS langlandsFamily
  ramanujanIffGrand :
    RAMANUJAN_GL M.satake ↔ GRAND_RH_PLUS langlandsFamily
  localConservationIffGrand :
    LocalConservation M.localAdapter ↔
      GRAND_RH_PLUS langlandsFamily
  globalLocalConservationIffGrand :
    GLOBAL_LOCAL_PLSI_CONSERVATION
      M.globalAdapter M.localAdapter ↔
        GRAND_RH_PLUS langlandsFamily
  allSlopeQQRHIffGrand :
    FamilyAllSlopeQQRH langlandsFamily ↔
      GRAND_RH_PLUS langlandsFamily
  cofinalSlopeQQRHIffGrand :
    FamilyCofinalSlopeQQRH langlandsFamily ↔
      GRAND_RH_PLUS langlandsFamily
  cayleyZeroLossIffGrand :
    FamilyCayleyZeroLoss cayleyIdentities langlandsFamily ↔
      GRAND_RH_PLUS langlandsFamily
  cayleySaturationIffGrand :
    FamilyCayleySaturation cayleyIdentities langlandsFamily ↔
      GRAND_RH_PLUS langlandsFamily
  unitEnergyIffGrand :
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities langlandsFamily ↔
        GRAND_RH_PLUS langlandsFamily
  inverseEnergyIffGrand :
    (∀ D : M.arithmeticData.Datum,
      InverseEnergyAt M.arithmeticData D) ↔
        GRAND_RH_PLUS langlandsFamily
  hardyApproximationIffGrand :
    (∀ D : M.arithmeticData.Datum,
      HardyApproximationAt M.arithmeticData D) ↔
        GRAND_RH_PLUS langlandsFamily
  gramClosureIffGrand :
    (∀ D : M.arithmeticData.Datum,
      GramClosureAt M.arithmeticData D) ↔
        GRAND_RH_PLUS langlandsFamily
  jensenClosureIffGrand :
    (∀ D : M.arithmeticData.Datum,
      JensenClosureAt M.arithmeticData D) ↔
        GRAND_RH_PLUS langlandsFamily

/-- Construct the complete replacement atlas from the three reverse interfaces. -/
def replacementEquivalenceAtlas
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M) :
    ReplacementEquivalenceAtlas M := by
  let hDedekind :
      DEDEKIND_RH dedekindFamily ↔ GRAND_RH_PLUS langlandsFamily :=
    DEDEKIND_RH_IFF_GRAND_RH_PLUS M R
  let hUniversal :
      UNIVERSAL_RH_PLUS M.universalFamily ↔
        GRAND_RH_PLUS langlandsFamily :=
    UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS M R
  let hGlobal :
      GlobalConservation M.globalAdapter ↔
        GRAND_RH_PLUS langlandsFamily :=
    PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      langlandsFamily M.globalAdapter
  let hUniversalConservation :
      GlobalConservation M.universalAdapter ↔
        GRAND_RH_PLUS langlandsFamily :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      M.universalFamily M.universalAdapter).trans hUniversal
  let hAHVRPNT :
      AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
        GRAND_RH_PLUS langlandsFamily :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans hGlobal
  let hArithmetic :
      GRAND_RH M.arithmeticData ↔ GRAND_RH_PLUS langlandsFamily :=
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
      M.arithmeticData langlandsFamily M.arithmeticAlignment).symm
  let hFinite :
      FiniteArithmeticBound M.arithmeticData ↔
        GRAND_RH_PLUS langlandsFamily :=
    (GRAND_RH_iff_finiteArithmeticBound
      M.arithmeticData M.arithmeticEquivalence).symm.trans hArithmetic
  let hGrandRamanujan :
      GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
    GRAND_RH_PLUS_IFF_RAMANUJAN_GL M R
  let hRamanujan :
      RAMANUJAN_GL M.satake ↔ GRAND_RH_PLUS langlandsFamily :=
    hGrandRamanujan.symm
  let hLocal :
      LocalConservation M.localAdapter ↔
        GRAND_RH_PLUS langlandsFamily :=
    (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
      M.satake M.localAdapter).trans hRamanujan
  let hGlobalLocal :
      GLOBAL_LOCAL_PLSI_CONSERVATION
        M.globalAdapter M.localAdapter ↔
          GRAND_RH_PLUS langlandsFamily :=
    (GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
      exactHVR langlandsFamily M.satake M.globalAdapter
      M.localAdapter M.hvrTransport M.centralCharacterUnitary).symm.trans
        hGlobal
  have hArithmeticAtlas :=
    GRAND_RH_ARITHMETIC_ATLAS
      M.arithmeticData M.arithmeticEquivalence
      M.arithmeticAtlasConditions
  rcases hArithmeticAtlas with
    ⟨hInverse, hHardy, hGram, hJensen, _⟩
  exact
    { dedekindIffGrand := hDedekind
      universalIffGrand := hUniversal
      universalConservationIffGrand := hUniversalConservation
      globalConservationIffGrand := hGlobal
      ahvrpntIffGrand := hAHVRPNT
      arithmeticGrandIffGrand := hArithmetic
      finiteArithmeticIffGrand := hFinite
      ramanujanIffGrand := hRamanujan
      localConservationIffGrand := hLocal
      globalLocalConservationIffGrand := hGlobalLocal
      allSlopeQQRHIffGrand :=
        (GRAND_RH_PLUS_iff_familyAllSlopeQQRH
          cayleyIdentities langlandsFamily).symm
      cofinalSlopeQQRHIffGrand :=
        (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH
          cayleyIdentities langlandsFamily).symm
      cayleyZeroLossIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss
          cayleyIdentities langlandsFamily).symm
      cayleySaturationIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleySaturation
          cayleyIdentities langlandsFamily).symm
      unitEnergyIffGrand :=
        (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation
          cayleyIdentities langlandsFamily).symm
      inverseEnergyIffGrand := hInverse.symm.trans hArithmetic
      hardyApproximationIffGrand := hHardy.symm.trans hArithmetic
      gramClosureIffGrand := hGram.symm.trans hArithmetic
      jensenClosureIffGrand := hJensen.symm.trans hArithmetic }

/-- Any one replacement endpoint may be used as the visible master anchor. -/
inductive ReplacementAnchor
    (M : ExactMasterBridgePackage) : Type
  | dedekind (h : DEDEKIND_RH dedekindFamily)
  | universal (h : UNIVERSAL_RH_PLUS M.universalFamily)
  | universalConservation (h : GlobalConservation M.universalAdapter)
  | globalConservation (h : GlobalConservation M.globalAdapter)
  | ahvrpnt (h : AHVRPNTUniversalResolventExhaustion M.weightedReadout)
  | arithmeticGrandRH (h : GRAND_RH M.arithmeticData)
  | finiteArithmetic (h : FiniteArithmeticBound M.arithmeticData)
  | ramanujan (h : RAMANUJAN_GL M.satake)
  | localConservation (h : LocalConservation M.localAdapter)
  | globalLocalConservation
      (h : GLOBAL_LOCAL_PLSI_CONSERVATION
        M.globalAdapter M.localAdapter)
  | allSlopeQQRH (h : FamilyAllSlopeQQRH langlandsFamily)
  | cofinalSlopeQQRH (h : FamilyCofinalSlopeQQRH langlandsFamily)
  | cayleyZeroLoss
      (h : FamilyCayleyZeroLoss cayleyIdentities langlandsFamily)
  | cayleySaturation
      (h : FamilyCayleySaturation cayleyIdentities langlandsFamily)
  | unitEnergy
      (h : FamilyCayleyUnitEnergyPreservation
        cayleyIdentities langlandsFamily)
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

/-- Normalize any replacement anchor to selected GrandRH-plus. -/
def grandRHPlusOfAnchor
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : ReplacementAnchor M) :
    GRAND_RH_PLUS langlandsFamily := by
  let E := replacementEquivalenceAtlas M R
  cases h with
  | dedekind h => exact E.dedekindIffGrand.mp h
  | universal h => exact E.universalIffGrand.mp h
  | universalConservation h =>
      exact E.universalConservationIffGrand.mp h
  | globalConservation h => exact E.globalConservationIffGrand.mp h
  | ahvrpnt h => exact E.ahvrpntIffGrand.mp h
  | arithmeticGrandRH h => exact E.arithmeticGrandIffGrand.mp h
  | finiteArithmetic h => exact E.finiteArithmeticIffGrand.mp h
  | ramanujan h => exact E.ramanujanIffGrand.mp h
  | localConservation h => exact E.localConservationIffGrand.mp h
  | globalLocalConservation h =>
      exact E.globalLocalConservationIffGrand.mp h
  | allSlopeQQRH h => exact E.allSlopeQQRHIffGrand.mp h
  | cofinalSlopeQQRH h => exact E.cofinalSlopeQQRHIffGrand.mp h
  | cayleyZeroLoss h => exact E.cayleyZeroLossIffGrand.mp h
  | cayleySaturation h => exact E.cayleySaturationIffGrand.mp h
  | unitEnergy h => exact E.unitEnergyIffGrand.mp h
  | inverseEnergy h => exact E.inverseEnergyIffGrand.mp h
  | hardyApproximation h => exact E.hardyApproximationIffGrand.mp h
  | gramClosure h => exact E.gramClosureIffGrand.mp h
  | jensenClosure h => exact E.jensenClosureIffGrand.mp h

/-- Any replacement endpoint reconstructs the entire exact master consequence
bundle once the three reverse interfaces are supplied. -/
def formalPropertiesOfAnchor
    (M : ExactMasterBridgePackage)
    (R : ReverseReplacementConditions M)
    (h : ReplacementAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus
    M (grandRHPlusOfAnchor M R h)

end SoftATierExactPLSIReplacementSpine
end LanglandsAssembly
