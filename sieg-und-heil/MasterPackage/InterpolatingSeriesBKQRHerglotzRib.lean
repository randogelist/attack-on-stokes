import MasterPackage.SeriesExpansionBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.InterpolatingSeriesBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open BKQRHerglotzSamplingRib
open SeriesExpansionBKQRHerglotzRib

/-!
# Interpolating BKQR/Herglotz series

The V20 frontier still carries marked-coordinate sampling as a separate exact
identification. This module derives it from a transparent Kronecker law on the
series coefficients:

* at `plusSample m`, the plus coefficients select coordinate `m` and all minus
  coefficients vanish;
* at `minusSample m`, the minus coefficients select coordinate `m` and all plus
  coefficients vanish.

Thus one interpolating series object supplies both the literal Herglotz series
and the exact BKQR sampling map.
-/

/-- An exact series expansion whose marked values select the two BKQR towers. -/
structure BKQRHerglotzInterpolatingSeriesExpansion
    (B : BKQRData)
    (H : HerglotzData) where
  series : BKQRHerglotzSeriesExpansion B H
  plusCoeff_plusSample :
    ∀ m n,
      series.plusCoeff (plusSample m) n =
        if n = m then (1 : ℂ) else 0
  minusCoeff_plusSample :
    ∀ m n,
      series.minusCoeff (plusSample m) n = 0
  plusCoeff_minusSample :
    ∀ m n,
      series.plusCoeff (minusSample m) n = 0
  minusCoeff_minusSample :
    ∀ m n,
      series.minusCoeff (minusSample m) n =
        if n = m then (1 : ℂ) else 0

/-- The plus marked coordinate recovers the plus BKQR moment exactly. -/
theorem BKQRHerglotzInterpolatingSeriesExpansion.profile_plusSample
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector)
    (r m : ℕ) :
    H.profile sector r (plusSample m) =
      (B.plusMoment sector r m : ℂ) := by
  rw [S.series.profile_eq_series]
  unfold coefficientProfileSeries
  simp_rw [S.plusCoeff_plusSample m, S.minusCoeff_plusSample m]
  simp

/-- The minus marked coordinate recovers the minus BKQR moment exactly. -/
theorem BKQRHerglotzInterpolatingSeriesExpansion.profile_minusSample
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector)
    (r m : ℕ) :
    H.profile sector r (minusSample m) =
      (B.minusMoment sector r m : ℂ) := by
  rw [S.series.profile_eq_series]
  unfold coefficientProfileSeries
  simp_rw [S.plusCoeff_minusSample m, S.minusCoeff_minusSample m]
  simp

/-- The plus marked coordinate recovers the plus target exactly. -/
theorem BKQRHerglotzInterpolatingSeriesExpansion.target_plusSample
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector)
    (m : ℕ) :
    H.targetProfile sector (plusSample m) =
      (B.plusTarget sector m : ℂ) := by
  rw [S.series.target_eq_series]
  unfold coefficientTargetSeries
  simp_rw [S.plusCoeff_plusSample m, S.minusCoeff_plusSample m]
  simp

/-- The minus marked coordinate recovers the minus target exactly. -/
theorem BKQRHerglotzInterpolatingSeriesExpansion.target_minusSample
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector)
    (m : ℕ) :
    H.targetProfile sector (minusSample m) =
      (B.minusTarget sector m : ℂ) := by
  rw [S.series.target_eq_series]
  unfold coefficientTargetSeries
  simp_rw [S.plusCoeff_minusSample m, S.minusCoeff_minusSample m]
  simp

/-- Kronecker interpolation supplies the exact marked-coordinate sampling packet. -/
def BKQRHerglotzInterpolatingSeriesExpansion.toSamplingIdentification
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H) :
    BKQRHerglotzSamplingIdentification B H where
  plusProfileRe := by
    intro sector r m
    simpa using congrArg Complex.re (S.profile_plusSample sector r m)
  minusProfileRe := by
    intro sector r m
    simpa using congrArg Complex.re (S.profile_minusSample sector r m)
  plusTargetRe := by
    intro sector m
    simpa using congrArg Complex.re (S.target_plusSample sector m)
  minusTargetRe := by
    intro sector m
    simpa using congrArg Complex.re (S.target_minusSample sector m)

/-- One interpolating series supplies the pointwise BKQR/Herglotz equivalence. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_INTERPOLATING_SERIES
    (B : BKQRData)
    (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_SERIES_EXPANSION
    B H S.toSamplingIdentification S.series sector

/-- One interpolating series supplies the full formulation equivalence. -/
theorem BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_INTERPOLATING_SERIES
    (B : BKQRData)
    (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H) :
    BKQRFormulation B ↔ HerglotzFormulation H := by
  constructor
  · intro h sector
    exact
      (BKQR_AT_IFF_HERGLOTZ_AT_OF_INTERPOLATING_SERIES
        B H S sector).mp (h sector)
  · intro h sector
    exact
      (BKQR_AT_IFF_HERGLOTZ_AT_OF_INTERPOLATING_SERIES
        B H S sector).mpr (h sector)

#print axioms MasterPackage.InterpolatingSeriesBKQRHerglotzRib.BKQRHerglotzInterpolatingSeriesExpansion.profile_plusSample
#print axioms MasterPackage.InterpolatingSeriesBKQRHerglotzRib.BKQRHerglotzInterpolatingSeriesExpansion.profile_minusSample
#print axioms MasterPackage.InterpolatingSeriesBKQRHerglotzRib.BKQRHerglotzInterpolatingSeriesExpansion.toSamplingIdentification
#print axioms MasterPackage.InterpolatingSeriesBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_INTERPOLATING_SERIES
#print axioms MasterPackage.InterpolatingSeriesBKQRHerglotzRib.BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_INTERPOLATING_SERIES

end MasterPackage.InterpolatingSeriesBKQRHerglotzRib
