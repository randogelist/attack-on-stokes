import AttackOnCollatz.AHVRSupportAnalyticCertificateBridge

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Executable finite prime-coalescence certificate batches

The existing cutoff table is proof-carrying: each entry already contains a
successful checker equation.  This module adds a genuinely finite raw batch and
one Boolean batch checker.  The batch is indexed exactly by the finite set of
prime inputs `2 < p <= X`.
-/

/-- Prime inputs requiring certificates at cutoff `X`. -/
def primeCoalescenceInputs (X : ℕ) : Finset ℕ :=
  (primesUpTo X).filter (fun p => 2 < p)

/-- Finite raw certificate data at cutoff `X`.  The domain is the subtype of the
finite input set, so this is a finite function rather than an unrestricted
natural-number stream. -/
structure RawPrimeCoalescenceBatch (X : ℕ) where
  certificate : ↥(primeCoalescenceInputs X) → RawPrimeCoalescenceCert

namespace RawPrimeCoalescenceBatch

/-- Logical validity of every raw certificate in the finite batch. -/
def Valid {X : ℕ} (batch : RawPrimeCoalescenceBatch X) : Prop :=
  ∀ i : ↥(primeCoalescenceInputs X),
    validPrimeCoalescenceCert i.1 (batch.certificate i)

/-- One executable Boolean check for the entire finite batch. -/
def check {X : ℕ} (batch : RawPrimeCoalescenceBatch X) : Bool :=
  (primeCoalescenceInputs X).attach.toList.all
    (fun i => checkPrimeCoalescenceCert i.1 (batch.certificate i))

/-- The finite Boolean checker is exactly equivalent to logical batch validity. -/
theorem check_eq_true_iff {X : ℕ} (batch : RawPrimeCoalescenceBatch X) :
    batch.check = true ↔ batch.Valid := by
  simp [check, Valid, List.all_eq_true,
    checkPrimeCoalescenceCert_eq_true_iff]

/-- Convert a successfully checked raw batch to the existing proof-carrying
cutoff table. -/
def toCheckedTable {X : ℕ} (batch : RawPrimeCoalescenceBatch X)
    (hChecked : batch.check = true) : CheckedRawPrimeCoalescenceTable X where
  certificate := by
    intro p hpMem hpgt
    let i : ↥(primeCoalescenceInputs X) :=
      ⟨p, Finset.mem_filter.mpr ⟨hpMem, hpgt⟩⟩
    refine
      { raw := batch.certificate i
        checked := ?_ }
    apply (checkPrimeCoalescenceCert_eq_true_iff p _).2
    exact (batch.check_eq_true_iff.mp hChecked) i

end RawPrimeCoalescenceBatch

/-- Forget proofs from a checked cutoff table and retain only its raw finite
batch. -/
noncomputable def rawPrimeCoalescenceBatchOfCheckedTable
    {X : ℕ} (table : CheckedRawPrimeCoalescenceTable X) :
    RawPrimeCoalescenceBatch X where
  certificate := fun i =>
    let hi := Finset.mem_filter.mp i.2
    (table.certificate i.1 hi.1 hi.2).raw

/-- The raw batch obtained from a checked table passes the batch checker. -/
theorem rawPrimeCoalescenceBatchOfCheckedTable_check
    {X : ℕ} (table : CheckedRawPrimeCoalescenceTable X) :
    (rawPrimeCoalescenceBatchOfCheckedTable table).check = true := by
  apply RawPrimeCoalescenceBatch.check_eq_true_iff.mpr
  intro i
  let hi := Finset.mem_filter.mp i.2
  have hChecked := (table.certificate i.1 hi.1 hi.2).checked
  have hValid :=
    (checkPrimeCoalescenceCert_eq_true_iff i.1 _).mp hChecked
  simpa [rawPrimeCoalescenceBatchOfCheckedTable, hi] using hValid

/-- At one cutoff, proof-carrying tables exist exactly when a finite raw batch
passes the executable Boolean checker. -/
theorem nonempty_checkedTable_iff_exists_checkedBatch (X : ℕ) :
    Nonempty (CheckedRawPrimeCoalescenceTable X) ↔
      ∃ batch : RawPrimeCoalescenceBatch X, batch.check = true := by
  constructor
  · rintro ⟨table⟩
    exact ⟨rawPrimeCoalescenceBatchOfCheckedTable table,
      rawPrimeCoalescenceBatchOfCheckedTable_check table⟩
  · rintro ⟨batch, hChecked⟩
    exact ⟨batch.toCheckedTable hChecked⟩

/-- A cutoff-indexed family of finite raw batches, each accepted by the local
Boolean checker. -/
structure CheckedRawPrimeCoalescenceBatchFamily where
  batch : ∀ X : ℕ, RawPrimeCoalescenceBatch X
  checked : ∀ X : ℕ, (batch X).check = true

/-- Restrict a global checked stream to executable finite batches. -/
noncomputable def checkedBatchFamilyOfGenerator
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    CheckedRawPrimeCoalescenceBatchFamily where
  batch := fun X =>
    rawPrimeCoalescenceBatchOfCheckedTable (raw.toTable X)
  checked := fun X =>
    rawPrimeCoalescenceBatchOfCheckedTable_check (raw.toTable X)

/-- Reconstruct the global checked stream from independently accepted finite
batches by using the batch at cutoff `p` for the prime input `p`. -/
noncomputable def checkedRawPrimeCoalescenceGeneratorOfBatchFamily
    (family : CheckedRawPrimeCoalescenceBatchFamily) :
    CheckedRawPrimeCoalescenceGenerator :=
  checkedRawPrimeCoalescenceGeneratorOfTables fun X =>
    ⟨(family.batch X).toCheckedTable (family.checked X)⟩

/-- Global checked streams and accepted finite batch families have exactly the
same inhabitance content. -/
theorem nonempty_checkedRawGenerator_iff_checkedBatchFamily :
    Nonempty CheckedRawPrimeCoalescenceGenerator ↔
      Nonempty CheckedRawPrimeCoalescenceBatchFamily := by
  constructor
  · rintro ⟨raw⟩
    exact ⟨checkedBatchFamilyOfGenerator raw⟩
  · rintro ⟨family⟩
    exact ⟨checkedRawPrimeCoalescenceGeneratorOfBatchFamily family⟩

/-- The canonical checked-raw stream and the executable batch-family interface
are equivalent at the level of existence. -/
theorem nonempty_certificateCheckedRaw_iff_checkedBatchFamily :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator ↔
      Nonempty CheckedRawPrimeCoalescenceBatchFamily := by
  constructor
  · rintro ⟨raw⟩
    let ahvrRaw : CheckedRawPrimeCoalescenceGenerator :=
      certificateCheckedRawPrimeDescentGeneratorToAHVR raw
    exact ⟨checkedBatchFamilyOfGenerator ahvrRaw⟩
  · rintro ⟨family⟩
    let ahvrRaw : CheckedRawPrimeCoalescenceGenerator :=
      checkedRawPrimeCoalescenceGeneratorOfBatchFamily family
    exact ⟨checkedRawPrimeCoalescenceGeneratorToCertificate ahvrRaw⟩

/-- Literature-aligned exact front door using only finite raw data and one
Boolean checker per cutoff. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty CheckedRawPrimeCoalescenceBatchFamily :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    hMazur hVariance).trans
      nonempty_certificateCheckedRaw_iff_checkedBatchFamily

/-- Principal-sharp executable-batch front door. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      Nonempty CheckedRawPrimeCoalescenceBatchFamily :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

/-- The canonical residual two-prime estimate implies existence of an accepted
finite raw certificate batch at every cutoff. -/
theorem checkedBatchFamily_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty CheckedRawPrimeCoalescenceBatchFamily :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
    hMazur hVariance).mp
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

end AttackOnCollatz
