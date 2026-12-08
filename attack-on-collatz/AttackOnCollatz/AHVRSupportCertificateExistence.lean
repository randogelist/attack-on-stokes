import AttackOnCollatz.AHVRSupportCertificateBridge

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact existence form of the prime-coalescence certificate front door

The preceding modules prove soundness of individual certificates and of global
certificate generators.  This module proves the converse packaging results:
proposition-level strict prime coalescence is equivalent to inhabitation of the
proof-carrying generator, the Boolean-checked raw generator, and the canonical
certificate generator.  It also gives a cofinal finite-table formulation that
can be checked cutoff by cutoff.
-/

/-- Proposition-level descent supplies a nonempty proof-carrying witness at
one prime.  The target is `Nonempty`, so no computational content is claimed. -/
theorem nonempty_primeCoalescenceWitness_of_descent
    (hDescent : PrimeCoalescenceDescent)
    (p : ℕ) (hp : Nat.Prime p) (hpgt : 2 < p) :
    Nonempty (PrimeCoalescenceWitness p) := by
  obtain ⟨q, hqPrime, hqLt, r, s, hMeet⟩ :=
    hDescent p hp hpgt
  exact ⟨{
    q := q
    prime_q := hqPrime
    q_lt := hqLt
    leftSteps := r
    rightSteps := s
    meet := hMeet
  }⟩

/-- Classical packaging of proposition-level prime coalescence into the global
proof-carrying generator interface. -/
noncomputable def primeCoalescenceCertificateGeneratorOfDescent
    (hDescent : PrimeCoalescenceDescent) :
    PrimeCoalescenceCertificateGenerator where
  certificate := fun p hp hpgt =>
    Classical.choice
      (nonempty_primeCoalescenceWitness_of_descent hDescent p hp hpgt)

/-- Strict prime coalescence is exactly inhabitation of the proof-carrying
generator type. -/
theorem primeCoalescenceDescent_iff_nonempty_certificateGenerator :
    PrimeCoalescenceDescent ↔
      Nonempty PrimeCoalescenceCertificateGenerator := by
  constructor
  · intro hDescent
    exact ⟨primeCoalescenceCertificateGeneratorOfDescent hDescent⟩
  · rintro ⟨generator⟩
    exact generator.toDescent

/-- Turn one proof-carrying witness into a Boolean-checked raw payload. -/
def PrimeCoalescenceWitness.toCheckedRaw
    {p : ℕ} (witness : PrimeCoalescenceWitness p) :
    CheckedRawPrimeCoalescenceCert p where
  raw := {
    q := witness.q
    leftSteps := witness.leftSteps
    rightSteps := witness.rightSteps
  }
  checked := by
    apply (checkPrimeCoalescenceCert_eq_true_iff p _).2
    exact ⟨witness.prime_q, witness.q_lt, witness.meet⟩

/-- Every proof-carrying global generator canonically yields a checked raw
certificate stream. -/
def PrimeCoalescenceCertificateGenerator.toCheckedRaw
    (generator : PrimeCoalescenceCertificateGenerator) :
    CheckedRawPrimeCoalescenceGenerator where
  certificate := fun p hp hpgt =>
    (generator.certificate p hp hpgt).toCheckedRaw

/-- Proof-carrying and Boolean-checked raw generator types have the same
inhabitance content. -/
theorem nonempty_primeCoalescenceGenerator_iff_checkedRaw :
    Nonempty PrimeCoalescenceCertificateGenerator ↔
      Nonempty CheckedRawPrimeCoalescenceGenerator := by
  constructor
  · rintro ⟨generator⟩
    exact ⟨generator.toCheckedRaw⟩
  · rintro ⟨raw⟩
    exact ⟨raw.toCertificateGenerator⟩

/-- The canonical proof-carrying and checked-raw descent generator interfaces
also have identical inhabitance content. -/
theorem nonempty_certificateGenerator_iff_checkedRaw :
    Nonempty Certificate.PrimeDescentGenerator ↔
      Nonempty Certificate.CheckedRawPrimeDescentGenerator := by
  constructor
  · rintro ⟨generator⟩
    let ahvrGenerator : PrimeCoalescenceCertificateGenerator :=
      certificatePrimeDescentGeneratorToAHVR generator
    let ahvrRaw : CheckedRawPrimeCoalescenceGenerator :=
      ahvrGenerator.toCheckedRaw
    exact ⟨checkedRawPrimeCoalescenceGeneratorToCertificate ahvrRaw⟩
  · rintro ⟨raw⟩
    exact ⟨raw.toGenerator⟩

/-- A finite checked table for every prime at most `X`. -/
structure CheckedRawPrimeCoalescenceTable (X : ℕ) where
  certificate :
    ∀ p : ℕ, p ∈ primesUpTo X → 2 < p →
      CheckedRawPrimeCoalescenceCert p

/-- Restrict a global checked stream to one finite prime cutoff. -/
def CheckedRawPrimeCoalescenceGenerator.toTable
    (raw : CheckedRawPrimeCoalescenceGenerator) (X : ℕ) :
    CheckedRawPrimeCoalescenceTable X where
  certificate := by
    intro p hpMem hpgt
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpMem).2
    exact raw.certificate p hpPrime hpgt

/-- Cofinal finite tables reconstruct the global checked stream by selecting
the table at cutoff `p` for the prime input `p`. -/
noncomputable def checkedRawPrimeCoalescenceGeneratorOfTables
    (tables : ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X)) :
    CheckedRawPrimeCoalescenceGenerator where
  certificate := by
    intro p hp hpgt
    let table : CheckedRawPrimeCoalescenceTable p :=
      Classical.choice (tables p)
    have hpMem : p ∈ primesUpTo p := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hp.one_le, le_rfl⟩, hp⟩
    exact table.certificate p hpMem hpgt

/-- A global checked generator exists exactly when every finite prime cutoff has
a checked certificate table. -/
theorem nonempty_checkedRawGenerator_iff_all_finiteTables :
    Nonempty CheckedRawPrimeCoalescenceGenerator ↔
      ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) := by
  constructor
  · rintro ⟨raw⟩ X
    exact ⟨raw.toTable X⟩
  · intro hTables
    exact ⟨checkedRawPrimeCoalescenceGeneratorOfTables hTables⟩

/-- Prime coalescence descent is exactly the cofinal finite checked-table
condition. -/
theorem primeCoalescenceDescent_iff_all_finiteTables :
    PrimeCoalescenceDescent ↔
      ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) :=
  primeCoalescenceDescent_iff_nonempty_certificateGenerator.trans
    (nonempty_primeCoalescenceGenerator_iff_checkedRaw.trans
      nonempty_checkedRawGenerator_iff_all_finiteTables)

/-- Literature-aligned exact front door using the AHVR proof-carrying generator. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_PRIME_GENERATOR
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty PrimeCoalescenceCertificateGenerator :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans
      primeCoalescenceDescent_iff_nonempty_certificateGenerator

/-- Literature-aligned exact front door using the canonical proof-carrying
descent generator. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CERTIFICATE_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty Certificate.PrimeDescentGenerator :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_PRIME_GENERATOR
    hMazur hVariance).trans
      nonempty_primeCoalescenceGenerator_iff_certificateGenerator

/-- Literature-aligned exact front door using canonical Boolean-checked raw
certificate streams. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CERTIFICATE_DESCENT
    hMazur hVariance).trans
      nonempty_certificateGenerator_iff_checkedRaw

/-- Cutoff-by-cutoff checked certificate formulation of ordinary Collatz. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans primeCoalescenceDescent_iff_all_finiteTables

/-- Principal-sharp canonical checked-raw front door. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

/-- Principal-sharp cutoff-by-cutoff checked table front door. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

end AttackOnCollatz
