import MasterPackage.ReducedCanonicalGPMasterV31

set_option autoImplicit false
noncomputable section

namespace MasterPackage.DirectChallengerEdges_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineTailTwinReductionV30
open AffinePrimePowerStrippingV31
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV31

/-! UNCOMPILED. Independent arithmetic/spectral paths without an
interpolating Herglotz premise. All external obligations are explicit. -/

theorem MASTER_AHVR_IFF_FOUR_RAW_ROOTS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      UNIVERSAL_RH_PLUS U ∧ SpectralSpecialisations.OnePointSector ∧
        AffineSector ∧ GoldbachAllRangeWeightedPositiveSector := by
  constructor
  · intro h
    exact ⟨SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
        AX.AX_CAYLEY_STRUCTURAL U (h .zeroLine),
      h .onePoint, h .affineCorrelation, h .goldbachReflection⟩
  · rintro ⟨hRH, hOne, hAffine, hGold⟩
    have hTail : AffineTailPrimeCountPositiveSector :=
      AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
        (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAffine).2 STRIPPING
    intro sector
    cases sector with
    | zeroLine =>
      exact (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
        AX.AX_CAYLEY_STRUCTURAL U).mp hRH
    | onePoint => exact hOne
    | affineCorrelation => exact hAffine
    | affineTail => exact hTail
    | twinPair =>
      exact AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
        (AFFINE_TAIL_TO_TWIN_PRIME hTail)
    | goldbachReflection => exact hGold

theorem RAW_ROOTS_TO_ALL_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (hRH : UNIVERSAL_RH_PLUS U) (hOne : SpectralSpecialisations.OnePointSector)
    (hAffine : AffineSector) (hGold : GoldbachAllRangeWeightedPositiveSector) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U AX
    ((MASTER_AHVR_IFF_FOUR_RAW_ROOTS U AX STRIPPING).mpr
      ⟨hRH, hOne, hAffine, hGold⟩)

theorem THREE_GP_TO_FOUR_FORMULATIONS_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (h : MASTER_FORMULATION_GP_THREE_SECTOR U AX P) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ∧
      MASTER_FORMULATION_GP_CANONICAL U AX P ∧
      HVRMomentFormulation (canonicalAllSectorHausdorffData U AX P) ∧
      BKQRFormulation (derivedBKQRData (canonicalAllSectorHausdorffData U AX P)) ∧
      CHALLENGERS U := by
  have hM := (MASTER_AHVR_IFF_THREE_SECTOR_GP U AX P STRIPPING).mpr h
  have hGP := (MASTER_AHVR_IFF_CANONICAL_GP U AX P).mp hM
  have hHVR := (CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT
    (canonicalAllSectorHausdorffData U AX P)).mp hGP
  have hBKQR := (HVR_MOMENT_IFF_DERIVED_BKQR
    (canonicalAllSectorHausdorffData U AX P)).mp hHVR
  exact ⟨hM, hGP, hHVR, hBKQR,
    MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U AX hM⟩

theorem AFFINE_SECTOR_TO_DICKSON_AND_TPC
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (h : AffineSector) :
    FiniteAffineSystem.DicksonConjecture ∧ AttackOnTPC.TwinPrimeConjecture := by
  have hTail := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp h).2 STRIPPING
  exact ⟨AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON hTail,
    AFFINE_TAIL_TO_TWIN_PRIME hTail⟩

end MasterPackage.DirectChallengerEdges_uncompiled
