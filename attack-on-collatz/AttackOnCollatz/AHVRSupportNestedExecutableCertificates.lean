import AttackOnCollatz.AHVRSupportPrimeDefectMajorant

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Restriction-compatible executable certificate towers

A checked global generator may depend syntactically on proofs of primality and
strictness. This module first normalizes it to one raw certificate function on
natural numbers. Restricting that uniform function to finite prime cutoffs then
produces batches that agree exactly under cutoff restriction.
-/

/-- Harmless payload used outside the prime inputs that require certificates. -/
def defaultRawPrimeCoalescenceCert : RawPrimeCoalescenceCert where
  q := 0
  leftSteps := 0
  rightSteps := 0

/-- A proof-stable global raw certificate function. The checker obligation is
required only on primes above two. -/
structure UniformCheckedRawPrimeCoalescenceGenerator where
  certificate : ℕ → RawPrimeCoalescenceCert
  checked :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      checkPrimeCoalescenceCert p (certificate p) = true

/-- Normalize the earlier proof-indexed checked stream to one certificate per
natural input. -/
noncomputable def uniformCheckedRawOfCheckedRaw
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    UniformCheckedRawPrimeCoalescenceGenerator where
  certificate := fun p =>
    if hp : Nat.Prime p then
      if hpgt : 2 < p then
        (raw.certificate p hp hpgt).raw
      else defaultRawPrimeCoalescenceCert
    else defaultRawPrimeCoalescenceCert
  checked := by
    intro p hp hpgt
    simp [hp, hpgt]
    exact (raw.certificate p hp hpgt).checked

/-- Forget proof stability and recover the original checked stream interface. -/
def UniformCheckedRawPrimeCoalescenceGenerator.toCheckedRaw
    (uniform : UniformCheckedRawPrimeCoalescenceGenerator) :
    CheckedRawPrimeCoalescenceGenerator where
  certificate := fun p hp hpgt =>
    { raw := uniform.certificate p
      checked := uniform.checked p hp hpgt }

/-- Proof-indexed and proof-stable checked global streams have the same
inhabitance content. -/
theorem nonempty_checkedRaw_iff_uniformCheckedRaw :
    Nonempty CheckedRawPrimeCoalescenceGenerator ↔
      Nonempty UniformCheckedRawPrimeCoalescenceGenerator := by
  constructor
  · rintro ⟨raw⟩
    exact ⟨uniformCheckedRawOfCheckedRaw raw⟩
  · rintro ⟨uniform⟩
    exact ⟨uniform.toCheckedRaw⟩

namespace UniformCheckedRawPrimeCoalescenceGenerator

/-- Restrict the uniform certificate function to one finite prime cutoff. -/
def toBatch (uniform : UniformCheckedRawPrimeCoalescenceGenerator)
    (X : ℕ) : RawPrimeCoalescenceBatch X where
  certificate := fun i => uniform.certificate i.1

/-- Every finite restriction passes the executable batch checker. -/
theorem toBatch_check
    (uniform : UniformCheckedRawPrimeCoalescenceGenerator) (X : ℕ) :
    (uniform.toBatch X).check = true := by
  apply RawPrimeCoalescenceBatch.check_eq_true_iff.mpr
  intro i
  rcases Finset.mem_filter.mp i.2 with ⟨hpMem, hpgt⟩
  have hpPrime : Nat.Prime i.1 := (Finset.mem_filter.mp hpMem).2
  have hChecked := uniform.checked i.1 hpPrime hpgt
  exact (checkPrimeCoalescenceCert_eq_true_iff i.1 _).mp hChecked

/-- Uniform finite restrictions agree definitionally under cutoff restriction. -/
theorem toBatch_restrict
    (uniform : UniformCheckedRawPrimeCoalescenceGenerator)
    {X Y : ℕ} (hXY : X ≤ Y) :
    (uniform.toBatch Y).restrict hXY = uniform.toBatch X := by
  rfl

end UniformCheckedRawPrimeCoalescenceGenerator

/-- A full tower of accepted finite raw batches with exact restriction
compatibility. -/
structure NestedCheckedRawPrimeCoalescenceBatches where
  batch : ∀ X : ℕ, RawPrimeCoalescenceBatch X
  checked : ∀ X : ℕ, (batch X).check = true
  restrict_eq :
    ∀ {X Y : ℕ} (hXY : X ≤ Y),
      (batch Y).restrict hXY = batch X

/-- A uniform global stream gives a restriction-compatible batch tower. -/
def UniformCheckedRawPrimeCoalescenceGenerator.toNestedBatches
    (uniform : UniformCheckedRawPrimeCoalescenceGenerator) :
    NestedCheckedRawPrimeCoalescenceBatches where
  batch := uniform.toBatch
  checked := uniform.toBatch_check
  restrict_eq := uniform.toBatch_restrict

/-- The prime input `p` belongs to the certificate domain at its own cutoff. -/
def primeSelfCoalescenceInput
    (p : ℕ) (hp : Nat.Prime p) (hpgt : 2 < p) :
    ↥(primeCoalescenceInputs p) := by
  refine ⟨p, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpgt⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨hp.one_le, le_rfl⟩, hp⟩

/-- Recover a uniform global stream from a compatible tower by reading the
batch at cutoff `p` for the input prime `p`. Compatibility is not needed for
soundness of this direction, but records the intended nested data layout. -/
noncomputable def NestedCheckedRawPrimeCoalescenceBatches.toUniform
    (tower : NestedCheckedRawPrimeCoalescenceBatches) :
    UniformCheckedRawPrimeCoalescenceGenerator where
  certificate := fun p =>
    if hp : Nat.Prime p then
      if hpgt : 2 < p then
        (tower.batch p).certificate (primeSelfCoalescenceInput p hp hpgt)
      else defaultRawPrimeCoalescenceCert
    else defaultRawPrimeCoalescenceCert
  checked := by
    intro p hp hpgt
    simp [hp, hpgt]
    have hValid :=
      (RawPrimeCoalescenceBatch.check_eq_true_iff.mp (tower.checked p))
        (primeSelfCoalescenceInput p hp hpgt)
    exact (checkPrimeCoalescenceCert_eq_true_iff p _).mpr hValid

/-- Checked global streams and nested executable batch towers have exactly the
same inhabitance content. -/
theorem nonempty_checkedRaw_iff_nestedBatches :
    Nonempty CheckedRawPrimeCoalescenceGenerator ↔
      Nonempty NestedCheckedRawPrimeCoalescenceBatches := by
  constructor
  · rintro ⟨raw⟩
    exact ⟨(uniformCheckedRawOfCheckedRaw raw).toNestedBatches⟩
  · rintro ⟨tower⟩
    exact ⟨tower.toUniform.toCheckedRaw⟩

/-- Canonical checked descent streams are equivalent to nested executable
batch towers. -/
theorem nonempty_certificateCheckedRaw_iff_nestedBatches :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator ↔
      Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_certificateCheckedRaw_iff_checkedBatchFamily.trans
    (nonempty_checkedBatchFamily_iff_cofinalCheckedBatches.trans
      (cofinalCheckedBatches_iff_nonempty_sequence.trans
        (by
          constructor
          · rintro ⟨sequence⟩
            let raw : CheckedRawPrimeCoalescenceGenerator :=
              checkedRawPrimeCoalescenceGeneratorOfBatchFamily
                (checkedBatchFamilyOfCofinal
                  (cofinalCheckedBatches_of_sequence sequence))
            exact ⟨(uniformCheckedRawOfCheckedRaw raw).toNestedBatches⟩
          · rintro ⟨tower⟩
            let raw : CheckedRawPrimeCoalescenceGenerator :=
              tower.toUniform.toCheckedRaw
            exact ⟨checkedCofinalSequenceOfCofinal
              (cofinalCheckedBatches_of_batchFamily
                (checkedBatchFamilyOfGenerator raw))⟩)))

/-- Direct simpler equivalence through the AHVR checked-stream bridge. -/
theorem nonempty_certificateCheckedRaw_iff_nestedBatches_direct :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator ↔
      Nonempty NestedCheckedRawPrimeCoalescenceBatches := by
  constructor
  · rintro ⟨raw⟩
    let ahvrRaw : CheckedRawPrimeCoalescenceGenerator :=
      certificateCheckedRawPrimeDescentGeneratorToAHVR raw
    exact ⟨(uniformCheckedRawOfCheckedRaw ahvrRaw).toNestedBatches⟩
  · rintro ⟨tower⟩
    let ahvrRaw : CheckedRawPrimeCoalescenceGenerator :=
      tower.toUniform.toCheckedRaw
    exact ⟨checkedRawPrimeCoalescenceGeneratorToCertificate ahvrRaw⟩

/-- Literature-aligned exact front door using a restriction-compatible tower
of accepted finite raw batches. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NESTED_CHECKED_BATCHES
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    hMazur hVariance).trans
      nonempty_certificateCheckedRaw_iff_nestedBatches_direct

/-- Any finite-state prime-defect majorant yields a compatible executable
batch tower. -/
theorem nonempty_nestedBatches_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_certificateCheckedRaw_iff_nestedBatches_direct.mp
    (nonempty_certificateCheckedRaw_of_primeDefectMajorant majorant)

/-- The canonical residual two-prime estimate yields a compatible executable
batch tower. -/
theorem nonempty_nestedBatches_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NESTED_CHECKED_BATCHES
    hMazur hVariance).mp
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

/-- Principal-sharp nested-batch front door. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_NESTED_CHECKED_BATCHES
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NESTED_CHECKED_BATCHES
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

end AttackOnCollatz
