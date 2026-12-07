import AttackOnCollatz.AHVRSupportPrimeDescent

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Proof-carrying prime coalescence certificates

The global mathematical obligation `PrimeCoalescenceDescent` is converted into
a data-oriented interface.  An untrusted producer emits three natural numbers:
a smaller prime candidate and two iterate counts.  A Boolean checker verifies
primality, strict descent, and the exact coalescence equation.  The proof kernel
uses only the checked equation.
-/

/-- Logical witness that the orbit of `p` coalesces with a smaller prime. -/
structure PrimeCoalescenceWitness (p : ℕ) : Prop where
  q : ℕ
  prime_q : Nat.Prime q
  q_lt : q < p
  leftSteps : ℕ
  rightSteps : ℕ
  meet : iterate leftSteps p = iterate rightSteps q

/-- A proof-carrying global generator of strict prime coalescence witnesses. -/
structure PrimeCoalescenceCertificateGenerator where
  certificate :
    ∀ p : ℕ, Nat.Prime p → 2 < p → PrimeCoalescenceWitness p

/-- Forget the packaging and recover the proposition-level descent statement. -/
theorem PrimeCoalescenceCertificateGenerator.toDescent
    (generator : PrimeCoalescenceCertificateGenerator) :
    PrimeCoalescenceDescent := by
  intro p hp hpgt
  obtain ⟨q, hqPrime, hqLt, r, s, hMeet⟩ :=
    generator.certificate p hp hpgt
  exact ⟨q, hqPrime, hqLt, r, s, hMeet⟩

/-- Untrusted finite certificate payload. -/
structure RawPrimeCoalescenceCert where
  q : ℕ
  leftSteps : ℕ
  rightSteps : ℕ
  deriving Repr, DecidableEq

/-- Exact proposition checked for a raw certificate. -/
def validPrimeCoalescenceCert
    (p : ℕ) (cert : RawPrimeCoalescenceCert) : Prop :=
  Nat.Prime cert.q ∧ cert.q < p ∧
    iterate cert.leftSteps p = iterate cert.rightSteps cert.q

/-- Executable checker for a raw strict-prime-coalescence certificate. -/
def checkPrimeCoalescenceCert
    (p : ℕ) (cert : RawPrimeCoalescenceCert) : Bool :=
  decide (validPrimeCoalescenceCert p cert)

/-- The Boolean checker is exactly equivalent to the logical validity
predicate. -/
theorem checkPrimeCoalescenceCert_eq_true_iff
    (p : ℕ) (cert : RawPrimeCoalescenceCert) :
    checkPrimeCoalescenceCert p cert = true ↔
      validPrimeCoalescenceCert p cert := by
  simp [checkPrimeCoalescenceCert]

/-- A raw payload together with a successful checker equation. -/
structure CheckedRawPrimeCoalescenceCert (p : ℕ) where
  raw : RawPrimeCoalescenceCert
  checked : checkPrimeCoalescenceCert p raw = true

/-- Soundness of one checked raw certificate. -/
theorem CheckedRawPrimeCoalescenceCert.toWitness
    {p : ℕ} (cert : CheckedRawPrimeCoalescenceCert p) :
    PrimeCoalescenceWitness p := by
  have hValid : validPrimeCoalescenceCert p cert.raw :=
    (checkPrimeCoalescenceCert_eq_true_iff p cert.raw).1 cert.checked
  exact
    { q := cert.raw.q
      prime_q := hValid.1
      q_lt := hValid.2.1
      leftSteps := cert.raw.leftSteps
      rightSteps := cert.raw.rightSteps
      meet := hValid.2.2 }

/-- Global data-oriented generator.  Its producer may be computational or
external; every returned payload must carry a successful local checker
identity. -/
structure CheckedRawPrimeCoalescenceGenerator where
  certificate :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      CheckedRawPrimeCoalescenceCert p

/-- Convert checked raw output into the proof-carrying generator consumed by
the logical spine. -/
def CheckedRawPrimeCoalescenceGenerator.toCertificateGenerator
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    PrimeCoalescenceCertificateGenerator where
  certificate := fun p hp hpgt =>
    (raw.certificate p hp hpgt).toWitness

/-- Checked raw certificates imply strict prime coalescence descent. -/
theorem CheckedRawPrimeCoalescenceGenerator.toDescent
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    PrimeCoalescenceDescent :=
  raw.toCertificateGenerator.toDescent

/-- Prime support follows from a proof-carrying coalescence generator. -/
theorem primeSupportCollatz_of_primeCoalescenceGenerator
    (generator : PrimeCoalescenceCertificateGenerator) :
    PrimeSupportCollatz :=
  primeSupportCollatz_of_coalescenceDescent generator.toDescent

/-- Prime support follows from Boolean-checked raw generator output. -/
theorem primeSupportCollatz_of_checkedRawPrimeCoalescenceGenerator
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    PrimeSupportCollatz :=
  primeSupportCollatz_of_primeCoalescenceGenerator
    raw.toCertificateGenerator

/-- Literature-aligned Collatz closure from a proof-carrying prime descent
generator. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (generator : PrimeCoalescenceCertificateGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance generator.toDescent

/-- Data-oriented closure from locally Boolean-checked raw certificates. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CHECKED_RAW_PRIME_COALESCENCE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
    hMazur hVariance raw.toCertificateGenerator

/-- Principal-sharp closure from the proof-carrying generator. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (generator : PrimeCoalescenceCertificateGenerator) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hSharp hBlocks hMazur).2 generator.toDescent

/-- Principal-sharp closure from Boolean-checked raw generator output. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_OF_CHECKED_RAW_PRIME_COALESCENCE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
    hSharp hBlocks hMazur raw.toCertificateGenerator

end AttackOnCollatz
