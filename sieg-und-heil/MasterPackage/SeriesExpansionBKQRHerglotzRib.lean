import MasterPackage.CoefficientExpansionBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.SeriesExpansionBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open CoefficientExpansionBKQRHerglotzRib

/-!
# Exact BKQR/Herglotz series expansions

The V19 coefficient interface defines finite truncations and bounds their
remainder, but it does not explicitly identify the full profile with the
corresponding infinite series.  This module adds that literal series semantics:

* both plus and minus coordinate series are summable;
* the full profile and target equal their two series;
* the distance from the exact series to its first `N` terms is bounded by
  `C / (N + 1)`.

The V19 coefficient-expansion object is then derived theoremically.
-/

/-- The full two-tower BKQR series for one cutoff profile. -/
def coefficientProfileSeries
    (B : BKQRData)
    (plusCoeff minusCoeff : ℂ → ℕ → ℂ)
    (sector : MasterSector)
    (r : ℕ)
    (z : ℂ) : ℂ :=
  (∑' m : ℕ,
      plusCoeff z m * (B.plusMoment sector r m : ℂ)) +
    (∑' m : ℕ,
      minusCoeff z m * (B.minusMoment sector r m : ℂ))

/-- The full two-tower BKQR series for one target profile. -/
def coefficientTargetSeries
    (B : BKQRData)
    (plusCoeff minusCoeff : ℂ → ℕ → ℂ)
    (sector : MasterSector)
    (z : ℂ) : ℂ :=
  (∑' m : ℕ,
      plusCoeff z m * (B.plusTarget sector m : ℂ)) +
    (∑' m : ℕ,
      minusCoeff z m * (B.minusTarget sector m : ℂ))

/--
An exact, summable BKQR-coordinate expansion of a Herglotz profile, with one
scaled reciprocal remainder bound.
-/
structure BKQRHerglotzSeriesExpansion
    (B : BKQRData)
    (H : HerglotzData) where
  plusCoeff : ℂ → ℕ → ℂ
  minusCoeff : ℂ → ℕ → ℂ
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  profile_plus_summable :
    ∀ sector r z,
      Summable (fun m : ℕ =>
        plusCoeff z m * (B.plusMoment sector r m : ℂ))
  profile_minus_summable :
    ∀ sector r z,
      Summable (fun m : ℕ =>
        minusCoeff z m * (B.minusMoment sector r m : ℂ))
  target_plus_summable :
    ∀ sector z,
      Summable (fun m : ℕ =>
        plusCoeff z m * (B.plusTarget sector m : ℂ))
  target_minus_summable :
    ∀ sector z,
      Summable (fun m : ℕ =>
        minusCoeff z m * (B.minusTarget sector m : ℂ))
  profile_eq_series :
    ∀ sector r z,
      H.profile sector r z =
        coefficientProfileSeries
          B plusCoeff minusCoeff sector r z
  target_eq_series :
    ∀ sector z,
      H.targetProfile sector z =
        coefficientTargetSeries
          B plusCoeff minusCoeff sector z
  profile_series_dist_le :
    ∀ N sector r z,
      dist
        (coefficientProfileSeries
          B plusCoeff minusCoeff sector r z)
        (coefficientProfileApprox
          B plusCoeff minusCoeff N sector r z) ≤
        constant / ((N : ℝ) + 1)
  target_series_dist_le :
    ∀ N sector z,
      dist
        (coefficientTargetApprox
          B plusCoeff minusCoeff N sector z)
        (coefficientTargetSeries
          B plusCoeff minusCoeff sector z) ≤
        constant / ((N : ℝ) + 1)

/-- Exact series semantics imply the V19 finite coefficient-expansion interface. -/
def BKQRHerglotzSeriesExpansion.toCoefficientExpansion
    {B : BKQRData}
    {H : HerglotzData}
    (S : BKQRHerglotzSeriesExpansion B H) :
    BKQRHerglotzCoefficientExpansion B H where
  plusCoeff := S.plusCoeff
  minusCoeff := S.minusCoeff
  constant := S.constant
  constant_nonneg := S.constant_nonneg
  profile_dist_le := by
    intro N sector r z
    calc
      dist (H.profile sector r z)
          (coefficientProfileApprox
            B S.plusCoeff S.minusCoeff N sector r z) =
        dist
          (coefficientProfileSeries
            B S.plusCoeff S.minusCoeff sector r z)
          (coefficientProfileApprox
            B S.plusCoeff S.minusCoeff N sector r z) := by
              rw [S.profile_eq_series sector r z]
      _ ≤ S.constant / ((N : ℝ) + 1) :=
        S.profile_series_dist_le N sector r z
  target_dist_le := by
    intro N sector z
    calc
      dist
          (coefficientTargetApprox
            B S.plusCoeff S.minusCoeff N sector z)
          (H.targetProfile sector z) =
        dist
          (coefficientTargetApprox
            B S.plusCoeff S.minusCoeff N sector z)
          (coefficientTargetSeries
            B S.plusCoeff S.minusCoeff sector z) := by
              rw [S.target_eq_series sector z]
      _ ≤ S.constant / ((N : ℝ) + 1) :=
        S.target_series_dist_le N sector z

/-- Exact series expansions reconstruct full Herglotz convergence from BKQR. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_SERIES_EXPANSION
    (B : BKQRData)
    (H : HerglotzData)
    (S : BKQRHerglotzSeriesExpansion B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector :=
  BKQR_AT_TO_HERGLOTZ_AT_OF_COEFFICIENT_EXPANSION
    B H S.toCoefficientExpansion sector h

/-- Exact sampled equivalence from a literal summable series expansion. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_SERIES_EXPANSION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingRib.BKQRHerglotzSamplingIdentification B H)
    (S : BKQRHerglotzSeriesExpansion B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_COEFFICIENT_EXPANSION
    B H I S.toCoefficientExpansion sector

#print axioms MasterPackage.SeriesExpansionBKQRHerglotzRib.BKQRHerglotzSeriesExpansion.toCoefficientExpansion
#print axioms MasterPackage.SeriesExpansionBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_SERIES_EXPANSION
#print axioms MasterPackage.SeriesExpansionBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_SERIES_EXPANSION

end MasterPackage.SeriesExpansionBKQRHerglotzRib
