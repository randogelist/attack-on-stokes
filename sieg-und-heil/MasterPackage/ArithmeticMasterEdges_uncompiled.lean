import MasterPackage.SingularSeriesEdges_uncompiled
import MasterPackage.OnePointDenseEdges_uncompiled
import MasterPackage.AffinePrimePowerNativeBoundV32
import MasterPackage.GoldbachExact
import MasterPackage.PublicFrontdoorV31

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ArithmeticMasterEdges_uncompiled

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32 AffineTailTwinReductionV30
open SingularSeriesEdges_uncompiled OnePointDenseEdges_uncompiled
open GoldbachExact GoldbachSectorGPRib
open MasterObligationsV5 NativeCayleyMinimalAX
open MomentBKQRRib CanonicalAllSectorGPMasterV28
open AHVRCanonicalGPBridgeV26 ReducedCanonicalGPMasterV31
open GenuineHerglotz InterpolatingSeriesBKQRHerglotzRib PublicFrontdoorV31

/-! SOURCE ONLY — UNCOMPILED.
Connect the literal arithmetic/spectral master directly to the six challengers
without any countable presentation or Herglotz carrier. The all-affine
singular-series positivity remains a premise or follows from the separately
exposed summable-deviation law. Twin positivity is constructed in the preceding
module, not supplied by an RH assumption. -/

theorem FIXED_SHIFT_HARDY_LITTLEWOOD_TO_TWIN_PRIME
    (h : FixedShiftSector) : AttackOnTPC.TwinPrimeConjecture :=
  HARDY_LITTLEWOOD_FIXED_SHIFT_AND_POSITIVE_TWIN_SERIES_TO_TPC h
    TWIN_SINGULAR_SERIES_POS_AND_CONVERGES.1

theorem AFFINE_HARDY_LITTLEWOOD_TO_DICKSON_OF_POSITIVE_SERIES
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries)
    (h : AffineSector) : FiniteAffineSystem.DicksonConjecture := by
  intro S hS R
  exact POSITIVE_CORRELATION_TO_COFINAL_PATTERN S hS.2.1
    (hPos S hS) (h S hS).2 R

theorem AFFINE_CORRELATION_TO_TAIL_OF_POSITIVE_SERIES
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries)
    (h : AffineNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL h
    (NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES hPos)

/-- A finite verified prefix and an independent eventual positive tail suffice.
No numerical verification or concrete cutoff is asserted. -/
theorem GOLDBACH_OF_PREFIX_AND_POSITIVE_TAIL
    (K : ℕ) (hPrefix : GoldbachValidUpTo K)
    (hTail : ∀ N : ℕ, K < N → 4 ≤ N → 2 ∣ N →
      0 < GoldbachConjecture.FiniteCore.weightedCount N) :
    GoldbachConjecture.FiniteCore.StrongGoldbach := by
  apply GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
  intro N h4 heven
  by_cases hNK : N ≤ K
  · exact hPrefix N hNK h4 heven
  · exact hTail N (lt_of_not_ge hNK) h4 heven

/-- Four literal laws, free of representational data. -/
def FourLiteralLaws (U : UniversalCompletedLFamily) : Prop :=
  UNIVERSAL_RH_PLUS U ∧
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL ∧
    AffineSector ∧ GoldbachConjecture.FiniteCore.StrongGoldbach

theorem MASTER_AHVR_TO_FOUR_LITERAL
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (h : MASTER_FORMULATION_AHVR_MINIMAL U AX) :
    FourLiteralLaws U :=
  ⟨SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      AX.AX_CAYLEY_STRUCTURAL U (h .zeroLine),
    SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT (h .onePoint),
    h .affineCorrelation,
    GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      (h .goldbachReflection)⟩

theorem FOUR_LITERAL_TO_MASTER_AHVR_OF_POSITIVE_SERIES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries)
    (h : FourLiteralLaws U) : MASTER_FORMULATION_AHVR_MINIMAL U AX := by
  rcases h with ⟨hZ, hOne, hAff, hGold⟩
  have hTail : AffineTailPrimeCountPositiveSector :=
    AFFINE_CORRELATION_TO_TAIL_OF_POSITIVE_SERIES hPos
      (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAff).2
  have hSix : SixSectorObligationsMinimal U AX := {
    ZERO_LINE := (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      AX.AX_CAYLEY_STRUCTURAL U).mp hZ
    ONE_POINT := SHARP_LIFT_IFF_LITERAL_AHVRPNT.mpr hOne
    AFFINE_CORRELATION := hAff
    AFFINE_TAIL := hTail
    TWIN_PAIR := AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
      (AFFINE_TAIL_TO_TWIN_PRIME hTail)
    GOLDBACH_REFLECTION :=
      STRONG_GOLDBACH_IFF_ALL_RANGE_WEIGHTED_POSITIVE.mp hGold
  }
  exact hSix.toMaster

theorem MASTER_AHVR_IFF_FOUR_LITERAL_OF_POSITIVE_SERIES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔ FourLiteralLaws U :=
  ⟨MASTER_AHVR_TO_FOUR_LITERAL U AX,
    FOUR_LITERAL_TO_MASTER_AHVR_OF_POSITIVE_SERIES U AX hPos⟩

theorem NATIVE_CAYLEY_MASTER_AHVR_IFF_FOUR_LITERAL_OF_DEVIATIONS
    (U : UniversalCompletedLFamily) (D : AffineSummableDeviations) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FourLiteralLaws U :=
  MASTER_AHVR_IFF_FOUR_LITERAL_OF_POSITIVE_SERIES
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    (fun S hS => (affine_deviations_supply_positive_series D S hS).1)

theorem FOUR_LITERAL_TO_SIX_CHALLENGERS_OF_DEVIATIONS
    (U : UniversalCompletedLFamily) (D : AffineSummableDeviations)
    (h : FourLiteralLaws U) : CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((NATIVE_CAYLEY_MASTER_AHVR_IFF_FOUR_LITERAL_OF_DEVIATIONS U D).mpr h)

/-- V32 integrated into the V31 public capstone: the stripping provider is
constructed from literal positive singular series. The other V31 inputs stay
explicit, including the potentially problematic original one-point presentation. -/
theorem NATIVE_CAYLEY_PUBLIC_CLOSURE_OF_POSITIVE_SERIES
    (U : UniversalCompletedLFamily) (H : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders U)
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries)
    (hGP : MASTER_FORMULATION_GP_THREE_SECTOR
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData (canonicalAllSectorHausdorffData
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) H.toHerglotzData) :
    NativeCayleyThreeSectorGPPublicClosureResultV31 U H P S :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    U H P (NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES hPos) hGP S

end MasterPackage.ArithmeticMasterEdges_uncompiled
