import MasterPackage.FrontierV23

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.HerglotzUniformTailObstruction_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open BKQRHerglotzSamplingRib
open CoefficientExpansionBKQRHerglotzRib
open InterpolatingSeriesBKQRHerglotzRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open GenuineHerglotz
open FrontierV23

/-! UNCOMPILED. A constant-one target contradicts global uniform tails
with unweighted Kronecker interpolation, even without any GP hypothesis. -/

theorem target_truncation_at_omitted_plus_sample
    (B : BKQRData) (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) (m : ℕ) :
    coefficientTargetApprox B S.series.plusCoeff S.series.minusCoeff
      m sector (plusSample m) = 0 := by
  unfold coefficientTargetApprox
  have hp :
      (∑ j ∈ Finset.range m,
        S.series.plusCoeff (plusSample m) j *
          (B.plusTarget sector j : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ m := Nat.ne_of_lt (Finset.mem_range.mp hj)
    simp [S.plusCoeff_plusSample m j, hne]
  have hn :
      (∑ j ∈ Finset.range m,
        S.series.minusCoeff (plusSample m) j *
          (B.minusTarget sector j : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _hj
    simp [S.minusCoeff_plusSample m j]
  rw [hp, hn, add_zero]

theorem UNIFORM_INTERPOLATION_FORCES_TARGET_DECAY
    (B : BKQRData) (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) (m : ℕ) :
    dist (0 : ℂ) (B.plusTarget sector m : ℂ) ≤
      S.series.constant / ((m : ℝ) + 1) := by
  have h := S.series.target_series_dist_le m sector (plusSample m)
  rw [target_truncation_at_omitted_plus_sample B H S sector m,
      ← S.series.target_eq_series sector (plusSample m),
      S.target_plusSample sector m] at h
  exact h

theorem NO_UNIFORM_INTERPOLATING_SERIES_OF_CONSTANT_ONE
    (B : BKQRData) (H : HerglotzData) (sector : MasterSector)
    (hOne : ∀ m : ℕ, B.plusTarget sector m = 1) :
    ¬ Nonempty (BKQRHerglotzInterpolatingSeriesExpansion B H) := by
  rintro ⟨S⟩
  obtain ⟨m, hm⟩ := exists_nat_gt S.series.constant
  have h := UNIFORM_INTERPOLATION_FORCES_TARGET_DECAY B H S sector m
  have hOneLe : (1 : ℝ) ≤ S.series.constant / ((m : ℝ) + 1) := by
    simpa [hOne m, dist_eq_norm] using h
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hle := (le_div_iff₀ hden).mp hOneLe
  linarith

theorem canonical_goldbach_plus_target
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) (m : ℕ) :
    (derivedBKQRData (canonicalAllSectorHausdorffData U AX P)).plusTarget
      .goldbachReflection m = 1 := by
  rfl

theorem NO_CANONICAL_UNIFORM_INTERPOLATING_SERIES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) (H : HerglotzData) :
    ¬ Nonempty (BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData (canonicalAllSectorHausdorffData U AX P)) H) :=
  NO_UNIFORM_INTERPOLATING_SERIES_OF_CONSTANT_ONE
    (derivedBKQRData (canonicalAllSectorHausdorffData U AX P)) H
    .goldbachReflection (canonical_goldbach_plus_target U AX P)

theorem MASTER_FRONTIER_V23_UNINHABITED
    (U : UniversalCompletedLFamily) (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) :
    ¬ Nonempty (MASTER_FRONTIER_V23 U D AX) := by
  rintro ⟨F⟩
  exact NO_CANONICAL_UNIFORM_INTERPOLATING_SERIES
    U AX F.AHVR_GP_PROVIDERS D.toHerglotzData
    ⟨F.BKQR_HERGLOTZ_INTERPOLATING_SERIES⟩

end MasterPackage.HerglotzUniformTailObstruction_uncompiled
