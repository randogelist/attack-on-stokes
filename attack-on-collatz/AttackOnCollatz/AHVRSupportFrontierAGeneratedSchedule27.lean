import AttackOnCollatz.AHVRSupportFrontierAGeneratedAHVR27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Cofinal schedule of generated finite prime checks

A successful generated batch at a larger cutoff restricts to every smaller
cutoff without changing its fuel.  Therefore one cofinal sequence of successful
finite checks supplies the all-cutoff generated family and, through the
AHVRPNT/Mazur receiver, the published Collatz conclusion.
-/

/-- The generated checker is downward closed in its prime cutoff. -/
theorem frontierAGeneratedPrimeCoalescenceBatch27_check_mono
    {X Y fuel : ℕ} (hXY : X ≤ Y)
    (hY : (frontierAGeneratedPrimeCoalescenceBatch27 Y fuel).check = true) :
    (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true := by
  have hYValid :
      (frontierAGeneratedPrimeCoalescenceBatch27 Y fuel).Valid :=
    (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
      (frontierAGeneratedPrimeCoalescenceBatch27 Y fuel)).1 hY
  apply (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    (frontierAGeneratedPrimeCoalescenceBatch27 X fuel)).2
  intro i
  have hiOuter := Finset.mem_filter.mp i.2
  have hiInner := Finset.mem_filter.mp hiOuter.1
  have hiIcc := Finset.mem_Icc.mp hiInner.1
  have hiMemY : i.1 ∈ frontierAPrimeCoalescenceInputs27 Y := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr
        ⟨hiIcc.1, hiIcc.2.trans hXY⟩, hiInner.2⟩
    · exact hiOuter.2
  let j : ↥(frontierAPrimeCoalescenceInputs27 Y) := ⟨i.1, hiMemY⟩
  have hj := hYValid j
  change Nat.Prime 2 ∧ 2 < i.1 ∧
    iterate (frontierAStepsToTwoFuel27 fuel i.1) i.1 = iterate 0 2 at hj
  change Nat.Prime 2 ∧ 2 < i.1 ∧
    iterate (frontierAStepsToTwoFuel27 fuel i.1) i.1 = iterate 0 2
  exact hj

/-- One cofinal sequence of successful generated finite checks. -/
structure FrontierAGeneratedPrimeBatchSchedule27 where
  cutoff : ℕ → ℕ
  fuel : ℕ → ℕ
  cofinal : ∀ X : ℕ, ∃ j : ℕ, X ≤ cutoff j
  checked : ∀ j : ℕ,
    (frontierAGeneratedPrimeCoalescenceBatch27 (cutoff j) (fuel j)).check = true

namespace FrontierAGeneratedPrimeBatchSchedule27

/-- A cofinal schedule fills every finite cutoff. -/
theorem batchFamily (S : FrontierAGeneratedPrimeBatchSchedule27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 := by
  intro X
  obtain ⟨j, hXj⟩ := S.cofinal X
  exact ⟨S.fuel j,
    frontierAGeneratedPrimeCoalescenceBatch27_check_mono
      hXj (S.checked j)⟩

/-- A cofinal schedule proves prime-start Collatz. -/
theorem primeSupport (S : FrontierAGeneratedPrimeBatchSchedule27) :
    FrontierAPrimeSupportCollatz27 :=
  Iff.mpr FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY S.batchFamily

/-- With the explicit AHVRPNT/Mazur inputs, a cofinal schedule proves the
published ordinary Collatz statement. -/
theorem publishedCollatz
    (S : FrontierAGeneratedPrimeBatchSchedule27)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY
    hMazur hVariance).2 S.batchFamily

end FrontierAGeneratedPrimeBatchSchedule27

/-- Public cofinal-schedule AHVRPNT/Mazur closure. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_COFINAL_GENERATED_PRIME_SCHEDULE
    (S : FrontierAGeneratedPrimeBatchSchedule27)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz :=
  S.publishedCollatz hMazur hVariance

end AttackOnCollatz
