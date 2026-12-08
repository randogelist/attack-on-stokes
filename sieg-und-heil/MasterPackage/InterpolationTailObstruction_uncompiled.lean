import MasterPackage.PublicFrontdoorV31

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.InterpolationTailObstruction

open LanglandsAssembly SectorIdentity SectorIdentityMinimal FiveFormulations
open MomentBKQRRib AHVRCanonicalGPBridgeV26 CanonicalAllSectorGPMasterV28
open BKQRHerglotzSamplingRib CoefficientExpansionBKQRHerglotzRib
open SeriesExpansionBKQRHerglotzRib InterpolatingSeriesBKQRHerglotzRib

/-!
SOURCE ONLY — UNCOMPILED.
The V21–V31 global-in-z reciprocal tail is incompatible with exact Kronecker
sampling on a tower whose plus target does not decay at least as 1/(m+1).
This is an obstruction to the provider, NOT a refutation of Goldbach or RH.
-/

/-- At the m-th plus sample the first m terms contain no active coordinate. -/
theorem target_truncation_at_own_sample_eq_zero
    (B : BKQRData) (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) (m : ℕ) :
    coefficientTargetApprox B S.series.plusCoeff S.series.minusCoeff
      m sector (plusSample m) = 0 := by
  unfold coefficientTargetApprox
  have hp :
      (∑ j ∈ Finset.range m,
        S.series.plusCoeff (plusSample m) j * (B.plusTarget sector j : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ m := Nat.ne_of_lt (Finset.mem_range.mp hj)
    rw [S.plusCoeff_plusSample m j, if_neg hne, zero_mul]
  have hm :
      (∑ j ∈ Finset.range m,
        S.series.minusCoeff (plusSample m) j * (B.minusTarget sector j : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _hj
    rw [S.minusCoeff_plusSample m j, zero_mul]
  rw [hp, hm, add_zero]

/-- Every plus target is forced to decay at the globally prescribed rate. -/
theorem INTERPOLATION_FORCES_PLUS_TARGET_DECAY
    (B : BKQRData) (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) (m : ℕ) :
    dist (0 : ℂ) (B.plusTarget sector m : ℂ) ≤
      S.series.constant / ((m : ℝ) + 1) := by
  have h := S.series.target_series_dist_le m sector (plusSample m)
  rw [← S.series.target_eq_series sector (plusSample m),
    target_truncation_at_own_sample_eq_zero B H S sector m,
    S.target_plusSample sector m] at h
  exact h

theorem NO_GLOBAL_INTERPOLATING_TAIL_OF_CONSTANT_ONE
    (B : BKQRData) (H : HerglotzData) (sector : MasterSector)
    (hOne : ∀ m : ℕ, B.plusTarget sector m = 1) :
    ¬ Nonempty (BKQRHerglotzInterpolatingSeriesExpansion B H) := by
  rintro ⟨S⟩
  obtain ⟨m, hm⟩ := exists_nat_gt S.series.constant
  have h := INTERPOLATION_FORCES_PLUS_TARGET_DECAY B H S sector m
  rw [hOne m] at h
  have h₁ : (1 : ℝ) ≤ S.series.constant / ((m : ℝ) + 1) := by
    simpa [dist_eq_norm] using h
  have h₂ := (le_div_iff₀ (show 0 < (m : ℝ) + 1 by positivity)).mp h₁
  linarith

/-- Literal V28+ canonical Goldbach target is identically one. Hence no
old globally uniform interpolating series exists for ANY Herglotz profile. -/
theorem CANONICAL_GOLDBACH_EXCLUDES_GLOBAL_INTERPOLATING_SERIES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) (H : HerglotzData) :
    ¬ Nonempty (BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData (canonicalAllSectorHausdorffData U AX P)) H) := by
  apply NO_GLOBAL_INTERPOLATING_TAIL_OF_CONSTANT_ONE
    _ H .goldbachReflection
  intro m
  rfl

#print axioms INTERPOLATION_FORCES_PLUS_TARGET_DECAY
#print axioms NO_GLOBAL_INTERPOLATING_TAIL_OF_CONSTANT_ONE
#print axioms CANONICAL_GOLDBACH_EXCLUDES_GLOBAL_INTERPOLATING_SERIES

end MasterPackage.InterpolationTailObstruction
