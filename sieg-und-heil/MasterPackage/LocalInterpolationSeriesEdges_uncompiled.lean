import MasterPackage.IndependentInterpolationEdges_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LocalInterpolationSeriesEdges_uncompiled

open SectorIdentity
open FiveFormulations
open BKQRHerglotzSamplingRib
open SeriesExpansionBKQRHerglotzRib
open TruncatedBKQRHerglotzRib
open IndependentInterpolationEdges

/-! UNCOMPILED. Refine the independent local-tail repair with literal
summability and Kronecker series semantics. Sampling is derived, not assumed.
No genuine analytic realization is supplied by this bridge. -/

structure LocalInterpolatingSeries (B : BKQRData) (H : HerglotzData) where
  tail : LocalTailExpansion B H
  profile_plus_summable : ∀ sector r z,
    Summable (fun m : ℕ => tail.plusCoeff z m * (B.plusMoment sector r m : ℂ))
  profile_minus_summable : ∀ sector r z,
    Summable (fun m : ℕ => tail.minusCoeff z m * (B.minusMoment sector r m : ℂ))
  target_plus_summable : ∀ sector z,
    Summable (fun m : ℕ => tail.plusCoeff z m * (B.plusTarget sector m : ℂ))
  target_minus_summable : ∀ sector z,
    Summable (fun m : ℕ => tail.minusCoeff z m * (B.minusTarget sector m : ℂ))
  profile_eq_series : ∀ sector r z,
    H.profile sector r z =
      coefficientProfileSeries B tail.plusCoeff tail.minusCoeff sector r z
  target_eq_series : ∀ sector z,
    H.targetProfile sector z =
      coefficientTargetSeries B tail.plusCoeff tail.minusCoeff sector z
  plusCoeff_plusSample : ∀ m n,
    tail.plusCoeff (plusSample m) n = if n = m then (1 : ℂ) else 0
  minusCoeff_plusSample : ∀ m n,
    tail.minusCoeff (plusSample m) n = 0
  plusCoeff_minusSample : ∀ m n,
    tail.plusCoeff (minusSample m) n = 0
  minusCoeff_minusSample : ∀ m n,
    tail.minusCoeff (minusSample m) n = if n = m then (1 : ℂ) else 0

def LocalInterpolatingSeries.toSamplingIdentification
    {B : BKQRData} {H : HerglotzData}
    (S : LocalInterpolatingSeries B H) :
    BKQRHerglotzSamplingIdentification B H where
  plusProfileRe := by
    intro sector r m
    have h : H.profile sector r (plusSample m) =
        (B.plusMoment sector r m : ℂ) := by
      rw [S.profile_eq_series]
      unfold coefficientProfileSeries
      simp_rw [S.plusCoeff_plusSample m, S.minusCoeff_plusSample m]
      simp
    simpa using congrArg Complex.re h
  minusProfileRe := by
    intro sector r m
    have h : H.profile sector r (minusSample m) =
        (B.minusMoment sector r m : ℂ) := by
      rw [S.profile_eq_series]
      unfold coefficientProfileSeries
      simp_rw [S.plusCoeff_minusSample m, S.minusCoeff_minusSample m]
      simp
    simpa using congrArg Complex.re h
  plusTargetRe := by
    intro sector m
    have h : H.targetProfile sector (plusSample m) =
        (B.plusTarget sector m : ℂ) := by
      rw [S.target_eq_series]
      unfold coefficientTargetSeries
      simp_rw [S.plusCoeff_plusSample m, S.minusCoeff_plusSample m]
      simp
    simpa using congrArg Complex.re h
  minusTargetRe := by
    intro sector m
    have h : H.targetProfile sector (minusSample m) =
        (B.minusTarget sector m : ℂ) := by
      rw [S.target_eq_series]
      unfold coefficientTargetSeries
      simp_rw [S.plusCoeff_minusSample m, S.minusCoeff_minusSample m]
      simp
    simpa using congrArg Complex.re h

theorem BKQR_IFF_HERGLOTZ_OF_LOCAL_INTERPOLATING_SERIES
    (B : BKQRData) (H : HerglotzData)
    (S : LocalInterpolatingSeries B H) :
    BKQRFormulation B ↔ HerglotzFormulation H :=
  BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_SAMPLING_AND_RECONSTRUCTION
    B H S.toSamplingIdentification
    (truncationRepresentationReconstruction B H S.tail.toRepresentation)

end MasterPackage.LocalInterpolationSeriesEdges_uncompiled
