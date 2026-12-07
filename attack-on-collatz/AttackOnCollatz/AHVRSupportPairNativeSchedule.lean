import AttackOnCollatz.AHVRSupportPairDecomposition

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace AttackOnCollatz

/-!
# Canonical native pair-cover schedule

The existing scalar dynamics theorem already selects, at every sufficiently
large cutoff, a depth whose complete finite dynamics budget is bounded by the
project rate.  Classical choice turns those depths into one moving schedule.
Every one-prime condition in `PairCoverOnePointDecay` is then a nonnegative
summand of that budget.  The only remaining hypothesis is convergence of the
gap-dependent coalescence pair mass along this fixed schedule.
-/

/-- The native scalar dynamics package supplies a pair-cover schedule with all
one-prime errors tending to zero. -/
theorem native_pairCoverSchedule_exists :
    ∃ schedule : PairCoverSchedule,
      (∀ᶠ X : ℕ in atTop,
        PairCoverScale X (schedule.barrier X)
          (schedule.coalescenceDepth X) (schedule.heavyDepth X)) ∧
      PairCoverOnePointDecay schedule := by
  obtain ⟨A, hA, X₀, hX₀, hSelect⟩ :=
    native_dynamicsScaleAbsorption native_primeCountLower
      (1 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  let depth : ℕ → ℕ := fun X =>
    if hX : X₀ ≤ X then Classical.choose (hSelect X hX) else 1
  have hDepthSpec (X : ℕ) (hX : X₀ ≤ X) :
      0 < depth X ∧ 2 ^ (100 * depth X) ≤ X ∧
        dynamicsBudget X (windowLength X) (depth X) 1 1 ≤ A * rate X := by
    dsimp [depth]
    rw [dif_pos hX]
    exact Classical.choose_spec (hSelect X hX)
  let schedule : PairCoverSchedule :=
    { barrier := fun X => scaleBarrier X (depth X)
      coalescenceDepth := depth
      heavyDepth := fun X => 5 * depth X }
  have hScale :
      ∀ᶠ X : ℕ in atTop,
        PairCoverScale X (schedule.barrier X)
          (schedule.coalescenceDepth X) (schedule.heavyDepth X) := by
    filter_upwards [eventually_ge_atTop X₀] with X hX
    simpa [schedule, PairCoverScale] using scale_condition X (depth X)
  have hModulus :
      ∀ᶠ X : ℕ in atTop,
        ((2 : ℕ) ^ (10 * schedule.heavyDepth X)) ^ 2 ≤ X := by
    filter_upwards [eventually_ge_atTop X₀] with X hX
    have hpow := (hDepthSpec X hX).2.1
    dsimp [schedule]
    rw [← pow_mul, show 10 * (5 * depth X) * 2 = 100 * depth X by omega]
    exact hpow
  have hBudgetNonneg :
      ∀ X : ℕ,
        0 ≤ dynamicsBudget X (windowLength X) (depth X) 1 1 := by
    intro X
    unfold dynamicsBudget
    positivity
  have hBudgetBound :
      ∀ᶠ X : ℕ in atTop,
        dynamicsBudget X (windowLength X) (depth X) 1 1 ≤ A * rate X := by
    filter_upwards [eventually_ge_atTop X₀] with X hX
    exact (hDepthSpec X hX).2.2
  have hUpperTendsto :
      Tendsto (fun X : ℕ => A * rate X) atTop (𝓝 0) := by
    simpa only [mul_zero] using collatzRate_tendsto_zero.const_mul A
  have hBudgetTendsto :
      Tendsto
        (fun X : ℕ => dynamicsBudget X (windowLength X) (depth X) 1 1)
        atTop (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall hBudgetNonneg)
      hBudgetBound hUpperTendsto
  have hSmallLe (X : ℕ) :
      (scaleBarrier X (depth X) : ℝ) /
          ((primesUpTo X).card : ℝ) ≤
        dynamicsBudget X (windowLength X) (depth X) 1 1 := by
    have hHeavy : 0 ≤ heavyFractionBound (5 * depth X) := by
      unfold heavyFractionBound
      positivity
    have hCoal : 0 ≤ coalescenceRate (depth X) (windowLength X) :=
      Real.sqrt_nonneg _
    have hInv : 0 ≤ ((primesUpTo X).card : ℝ)⁻¹ := by positivity
    unfold dynamicsBudget
    norm_num
    nlinarith
  have hHeavyLe (X : ℕ) :
      heavyFractionBound (5 * depth X) ≤
        dynamicsBudget X (windowLength X) (depth X) 1 1 := by
    have hSmall :
        0 ≤ (scaleBarrier X (depth X) : ℝ) /
          ((primesUpTo X).card : ℝ) := by positivity
    have hCoal : 0 ≤ coalescenceRate (depth X) (windowLength X) :=
      Real.sqrt_nonneg _
    have hInv : 0 ≤ ((primesUpTo X).card : ℝ)⁻¹ := by positivity
    unfold dynamicsBudget
    norm_num
    nlinarith
  have hInverseLe (X : ℕ) :
      ((primesUpTo X).card : ℝ)⁻¹ ≤
        dynamicsBudget X (windowLength X) (depth X) 1 1 := by
    have hSmall :
        0 ≤ (scaleBarrier X (depth X) : ℝ) /
          ((primesUpTo X).card : ℝ) := by positivity
    have hHeavy : 0 ≤ heavyFractionBound (5 * depth X) := by
      unfold heavyFractionBound
      positivity
    have hCoal : 0 ≤ coalescenceRate (depth X) (windowLength X) :=
      Real.sqrt_nonneg _
    have hInv : 0 ≤ ((primesUpTo X).card : ℝ)⁻¹ := by positivity
    unfold dynamicsBudget
    norm_num
    nlinarith
  have hSmallTendsto :
      Tendsto
        (fun X : ℕ =>
          (scaleBarrier X (depth X) : ℝ) /
            ((primesUpTo X).card : ℝ))
        atTop (𝓝 0) := by
    exact squeeze_zero'
      (Filter.Eventually.of_forall (fun X => by positivity))
      (Filter.Eventually.of_forall hSmallLe) hBudgetTendsto
  have hHeavyTendsto :
      Tendsto (fun X : ℕ => heavyFractionBound (5 * depth X))
        atTop (𝓝 0) := by
    exact squeeze_zero'
      (Filter.Eventually.of_forall (fun X => by
        unfold heavyFractionBound
        positivity))
      (Filter.Eventually.of_forall hHeavyLe) hBudgetTendsto
  have hInverseTendsto :
      Tendsto (fun X : ℕ => ((primesUpTo X).card : ℝ)⁻¹)
        atTop (𝓝 0) := by
    exact squeeze_zero'
      (Filter.Eventually.of_forall (fun X => by positivity))
      (Filter.Eventually.of_forall hInverseLe) hBudgetTendsto
  refine ⟨schedule, hScale, ?_⟩
  refine
    { cutoff_ge_two := eventually_ge_atTop 2
      heavy_modulus := hModulus
      small_ratio_zero := ?_
      heavy_fraction_zero := ?_
      inverse_prime_count_zero := hInverseTendsto }
  · simpa [schedule] using hSmallTendsto
  · simpa [schedule] using hHeavyTendsto

/-- A fixed canonical schedule extracted from the native scalar construction. -/
noncomputable def nativePairCoverSchedule : PairCoverSchedule :=
  Classical.choose native_pairCoverSchedule_exists

theorem nativePairCoverSchedule_scale :
    ∀ᶠ X : ℕ in atTop,
      PairCoverScale X (nativePairCoverSchedule.barrier X)
        (nativePairCoverSchedule.coalescenceDepth X)
        (nativePairCoverSchedule.heavyDepth X) :=
  (Classical.choose_spec native_pairCoverSchedule_exists).1

theorem nativePairCoverSchedule_onePoint :
    PairCoverOnePointDecay nativePairCoverSchedule :=
  (Classical.choose_spec native_pairCoverSchedule_exists).2

/-- The sole residual two-prime statement along the canonical native schedule. -/
def CollatzNativePairCoalescenceMassZero : Prop :=
  Tendsto
    (fun X : ℕ =>
      pairCoalescenceMass X (nativePairCoverSchedule.coalescenceDepth X))
    atTop (𝓝 0)

/-- The residual statement supplies the reduced moving coalescence provider. -/
theorem movingPairCoalescenceMassZero_of_native
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    CollatzMovingPairCoalescenceMassZero :=
  ⟨nativePairCoverSchedule, nativePairCoverSchedule_scale,
    nativePairCoverSchedule_onePoint, hResidual⟩

/-- Literature-aligned capstone with only the canonical residual two-prime
coalescence statement left above the established scalar schedule. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_COALESCENCE_MASS_CLOSURE
    hMazur hVariance
    (movingPairCoalescenceMassZero_of_native hResidual)

/-- Principal-sharp form with the same single residual two-prime statement. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_COALESCENCE_MASS_CLOSURE
    hSharp hBlocks hMazur
    (movingPairCoalescenceMassZero_of_native hResidual)

end AttackOnCollatz
