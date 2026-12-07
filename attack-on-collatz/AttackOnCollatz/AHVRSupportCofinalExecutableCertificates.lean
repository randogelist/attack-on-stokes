import AttackOnCollatz.AHVRSupportExecutableCertificates

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Cofinal executable prime-coalescence certificate batches

The executable certificate layer initially asks for one accepted finite batch at
every cutoff.  A cofinal family is enough: an accepted batch at a larger cutoff
can be restricted to any smaller cutoff.  This module formalizes that
restriction and proves exact equivalence between global checked streams, full
batch families, cofinal batch witnesses, and cofinal batch sequences.
-/

/-- The finite prime input sets are monotone in the cutoff. -/
theorem primeCoalescenceInputs_mono {X Y : ℕ} (hXY : X ≤ Y) :
    primeCoalescenceInputs X ⊆ primeCoalescenceInputs Y := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpX, hpgt⟩
  rcases Finset.mem_filter.mp hpX with ⟨hpStart, hpPrime⟩
  rcases Finset.mem_Icc.mp hpStart with ⟨hpOne, hpLeX⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpgt⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨hpOne, hpLeX.trans hXY⟩, hpPrime⟩

namespace RawPrimeCoalescenceBatch

/-- Restrict a raw batch at cutoff `Y` to a smaller cutoff `X`. -/
def restrict {X Y : ℕ} (batch : RawPrimeCoalescenceBatch Y)
    (hXY : X ≤ Y) : RawPrimeCoalescenceBatch X where
  certificate := fun i =>
    batch.certificate
      ⟨i.1, primeCoalescenceInputs_mono hXY i.2⟩

/-- Acceptance of a raw batch is preserved by cutoff restriction. -/
theorem restrict_check {X Y : ℕ} (batch : RawPrimeCoalescenceBatch Y)
    (hXY : X ≤ Y) (hChecked : batch.check = true) :
    (batch.restrict hXY).check = true := by
  apply check_eq_true_iff.mpr
  intro i
  have hValid := (check_eq_true_iff.mp hChecked)
    ⟨i.1, primeCoalescenceInputs_mono hXY i.2⟩
  exact hValid

end RawPrimeCoalescenceBatch

/-- One accepted finite batch whose cutoff lies above a prescribed threshold. -/
structure CheckedPrimeBatchAbove (X₀ : ℕ) where
  cutoff : ℕ
  cutoff_ge : X₀ ≤ cutoff
  batch : RawPrimeCoalescenceBatch cutoff
  checked : batch.check = true

/-- Existence of accepted finite certificate batches at arbitrarily large
cutoffs. -/
def CofinalCheckedPrimeCoalescenceBatches : Prop :=
  ∀ X₀ : ℕ, Nonempty (CheckedPrimeBatchAbove X₀)

/-- A full accepted batch family is automatically cofinal. -/
theorem cofinalCheckedBatches_of_batchFamily
    (family : CheckedRawPrimeCoalescenceBatchFamily) :
    CofinalCheckedPrimeCoalescenceBatches := by
  intro X₀
  exact ⟨{
    cutoff := X₀
    cutoff_ge := le_rfl
    batch := family.batch X₀
    checked := family.checked X₀
  }⟩

/-- A canonical classical choice of one accepted batch above each threshold. -/
noncomputable def chosenCheckedPrimeBatchAbove
    (hCofinal : CofinalCheckedPrimeCoalescenceBatches) (X₀ : ℕ) :
    CheckedPrimeBatchAbove X₀ :=
  Classical.choice (hCofinal X₀)

/-- Cofinal accepted batches reconstruct a full accepted batch family by
restricting the chosen batch above `X` back to cutoff `X`. -/
noncomputable def checkedBatchFamilyOfCofinal
    (hCofinal : CofinalCheckedPrimeCoalescenceBatches) :
    CheckedRawPrimeCoalescenceBatchFamily where
  batch := fun X =>
    let witness := chosenCheckedPrimeBatchAbove hCofinal X
    witness.batch.restrict witness.cutoff_ge
  checked := by
    intro X
    change
      ((chosenCheckedPrimeBatchAbove hCofinal X).batch.restrict
        (chosenCheckedPrimeBatchAbove hCofinal X).cutoff_ge).check = true
    exact RawPrimeCoalescenceBatch.restrict_check
      (chosenCheckedPrimeBatchAbove hCofinal X).batch
      (chosenCheckedPrimeBatchAbove hCofinal X).cutoff_ge
      (chosenCheckedPrimeBatchAbove hCofinal X).checked

/-- Full accepted families and cofinal accepted batches have exactly the same
inhabitance content. -/
theorem nonempty_checkedBatchFamily_iff_cofinalCheckedBatches :
    Nonempty CheckedRawPrimeCoalescenceBatchFamily ↔
      CofinalCheckedPrimeCoalescenceBatches := by
  constructor
  · rintro ⟨family⟩
    exact cofinalCheckedBatches_of_batchFamily family
  · intro hCofinal
    exact ⟨checkedBatchFamilyOfCofinal hCofinal⟩

/-- A sequence of accepted batches whose `n`th cutoff is at least `n`.  No
monotonicity between consecutive cutoffs is needed. -/
structure CheckedRawPrimeCoalescenceCofinalSequence where
  cutoff : ℕ → ℕ
  cutoff_ge_index : ∀ n : ℕ, n ≤ cutoff n
  batch : ∀ n : ℕ, RawPrimeCoalescenceBatch (cutoff n)
  checked : ∀ n : ℕ, (batch n).check = true

/-- A cofinal sequence directly supplies cofinal accepted batches. -/
theorem cofinalCheckedBatches_of_sequence
    (sequence : CheckedRawPrimeCoalescenceCofinalSequence) :
    CofinalCheckedPrimeCoalescenceBatches := by
  intro X₀
  exact ⟨{
    cutoff := sequence.cutoff X₀
    cutoff_ge := sequence.cutoff_ge_index X₀
    batch := sequence.batch X₀
    checked := sequence.checked X₀
  }⟩

/-- Classical extraction of a cofinal accepted sequence from the cofinal
existence proposition. -/
noncomputable def checkedCofinalSequenceOfCofinal
    (hCofinal : CofinalCheckedPrimeCoalescenceBatches) :
    CheckedRawPrimeCoalescenceCofinalSequence where
  cutoff := fun n => (chosenCheckedPrimeBatchAbove hCofinal n).cutoff
  cutoff_ge_index := fun n =>
    (chosenCheckedPrimeBatchAbove hCofinal n).cutoff_ge
  batch := fun n => (chosenCheckedPrimeBatchAbove hCofinal n).batch
  checked := fun n => (chosenCheckedPrimeBatchAbove hCofinal n).checked

/-- Cofinal batch existence is exactly inhabitation of a cofinal accepted
batch sequence. -/
theorem cofinalCheckedBatches_iff_nonempty_sequence :
    CofinalCheckedPrimeCoalescenceBatches ↔
      Nonempty CheckedRawPrimeCoalescenceCofinalSequence := by
  constructor
  · intro hCofinal
    exact ⟨checkedCofinalSequenceOfCofinal hCofinal⟩
  · rintro ⟨sequence⟩
    exact cofinalCheckedBatches_of_sequence sequence

/-- Full batch families and cofinal batch sequences are existence-equivalent. -/
theorem nonempty_checkedBatchFamily_iff_nonempty_cofinalSequence :
    Nonempty CheckedRawPrimeCoalescenceBatchFamily ↔
      Nonempty CheckedRawPrimeCoalescenceCofinalSequence :=
  nonempty_checkedBatchFamily_iff_cofinalCheckedBatches.trans
    cofinalCheckedBatches_iff_nonempty_sequence

/-- Literature-aligned exact front door using only arbitrarily large accepted
finite batches. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_CHECKED_BATCHES
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ CofinalCheckedPrimeCoalescenceBatches :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    hMazur hVariance).trans
      nonempty_checkedBatchFamily_iff_cofinalCheckedBatches

/-- Equivalent cofinal-sequence form. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_COFINAL_BATCH_SEQUENCE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty CheckedRawPrimeCoalescenceCofinalSequence :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    hMazur hVariance).trans
      nonempty_checkedBatchFamily_iff_nonempty_cofinalSequence

/-- Principal-sharp cofinal-batch front door. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_CHECKED_BATCHES
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ CofinalCheckedPrimeCoalescenceBatches :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_CHECKED_BATCHES
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

/-- The canonical residual two-prime estimate implies accepted batches at
arbitrarily large cutoffs. -/
theorem cofinalCheckedBatches_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    CofinalCheckedPrimeCoalescenceBatches :=
  nonempty_checkedBatchFamily_iff_cofinalCheckedBatches.mp
    (checkedBatchFamily_of_nativePairCoalescenceMassZero
      hMazur hVariance hResidual)

/-- The same analytic residual yields a cofinal accepted batch sequence. -/
theorem nonempty_cofinalBatchSequence_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty CheckedRawPrimeCoalescenceCofinalSequence :=
  cofinalCheckedBatches_iff_nonempty_sequence.mp
    (cofinalCheckedBatches_of_nativePairCoalescenceMassZero
      hMazur hVariance hResidual)

end AttackOnCollatz
