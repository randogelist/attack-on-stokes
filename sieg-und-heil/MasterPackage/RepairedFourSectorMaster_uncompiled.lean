import MasterPackage.DirectChallengerEdges_uncompiled
import MasterPackage.IndependentDenseOnePointEdges_uncompiled
import MasterPackage.LocalInterpolationSeriesEdges_uncompiled
import MasterPackage.AffineSingularSeriesPositivityV33
import MasterPackage.NativeCayleyMinimalAX
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

namespace MasterPackage.RepairedFourSectorMaster_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open ZeroLineSectorGPRib
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31
open AffineSingularSeriesPositivityV33
open NativeCayleyMinimalAX
open IndependentDenseOnePointEdges
open DirectChallengerEdges_uncompiled
open LocalInterpolationSeriesEdges_uncompiled
open GenuineHerglotz

/-! UNCOMPILED. Integrate the independent approximate one-point carrier,
native V33 stripping candidate, and local interpolation repair. Unlike V31
the four-coordinate root does not supply an assumed sharp reconstruction
endpoint. Existence of the approximate presentation and the genuine local
series remains an explicit obligation. -/

def REPAIRED_GP_FOUR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) : Prop :=
  GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .zeroLine ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .onePoint ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .affineCorrelation ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .goldbachReflection

theorem REPAIRED_MASTER_IFF_FOUR_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔ REPAIRED_GP_FOUR U AX P0 P := by
  let atlas := REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P hs
  constructor
  · intro h
    exact ⟨(atlas .zeroLine).mp (h .zeroLine),
      (atlas .onePoint).mp (h .onePoint),
      (atlas .affineCorrelation).mp (h .affineCorrelation),
      (atlas .goldbachReflection).mp (h .goldbachReflection)⟩
  · rintro ⟨hZ, hOne, hA, hG⟩
    have hRH := SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      AX.AX_CAYLEY_STRUCTURAL U ((atlas .zeroLine).mpr hZ)
    exact (MASTER_AHVR_IFF_FOUR_RAW_ROOTS U AX STRIPPING).mpr
      ⟨hRH, (atlas .onePoint).mpr hOne,
        (atlas .affineCorrelation).mpr hA, (atlas .goldbachReflection).mpr hG⟩

theorem REPAIRED_FOUR_GP_TO_ALL_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector)
    (h : REPAIRED_GP_FOUR U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U
    NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((REPAIRED_MASTER_IFF_FOUR_GP U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      P0 P hs NATIVE_AFFINE_PRIME_POWER_STRIPPING).mpr h)

/-- The corrected five formulations, with non-circular one-point root
and no globally uniform interpolation constant. -/
theorem REPAIRED_FOUR_GP_TO_FIVE_FORMULATIONS_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (D : GenuineHerglotzData)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector)
    (h : REPAIRED_GP_FOUR U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)
    (S : LocalInterpolatingSeries
      (derivedBKQRData (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P))
      D.toHerglotzData) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ∧
      GPTraceMomentFormulation (gpTraceDataOfHausdorff
        (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)) ∧
      HVRMomentFormulation (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P) ∧
      BKQRFormulation (derivedBKQRData
        (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)) ∧
      GenuineHerglotzFormulation D ∧ CHALLENGERS U := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  let M := repairedTower U AX P0 P
  have hM : MASTER_FORMULATION_AHVR_MINIMAL U AX :=
    (REPAIRED_MASTER_IFF_FOUR_GP U AX P0 P hs
      NATIVE_AFFINE_PRIME_POWER_STRIPPING).mpr h
  have hGP : GPTraceMomentFormulation (gpTraceDataOfHausdorff M) := by
    intro sector
    exact (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P hs sector).mp (hM sector)
  have hHVR := (CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT M).mp hGP
  have hBKQR := (HVR_MOMENT_IFF_DERIVED_BKQR M).mp hHVR
  have hHerglotz := (BKQR_IFF_HERGLOTZ_OF_LOCAL_INTERPOLATING_SERIES
    (derivedBKQRData M) D.toHerglotzData S).mp hBKQR
  exact ⟨hM, hGP, hHVR, hBKQR, hHerglotz,
    MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U AX hM⟩

end MasterPackage.RepairedFourSectorMaster_uncompiled
