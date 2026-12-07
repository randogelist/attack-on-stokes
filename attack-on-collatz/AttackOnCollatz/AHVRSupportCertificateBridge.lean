import AttackOnCollatz.AHVRSupportPrimeCertificate
import AttackOnCollatz.CertificateSpine

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Canonical certificate bridge for the AHVR prime-support spine

The AHVR prime-support branch and the existing A-tier certificate kernel use
identical mathematical data: a strictly smaller prime and a finite
coalescence equation.  This module proves lossless conversions between the two
interfaces, including their Boolean-checked raw forms.
-/

/-- Convert the AHVR proof-carrying witness to the canonical certificate type. -/
def primeCoalescenceWitnessToCertificate {p : ℕ}
    (witness : PrimeCoalescenceWitness p) :
    Certificate.PrimeDescentCert p where
  q := witness.q
  prime_q := witness.prime_q
  smaller := witness.q_lt
  pSteps := witness.leftSteps
  qSteps := witness.rightSteps
  meet := witness.meet

/-- Convert the canonical certificate to the AHVR proof-carrying witness. -/
def certificatePrimeDescentCertToAHVR {p : ℕ}
    (cert : Certificate.PrimeDescentCert p) :
    PrimeCoalescenceWitness p where
  q := cert.q
  prime_q := cert.prime_q
  q_lt := cert.smaller
  leftSteps := cert.pSteps
  rightSteps := cert.qSteps
  meet := cert.meet

@[simp] theorem ahvrCertificateRoundTrip {p : ℕ}
    (witness : PrimeCoalescenceWitness p) :
    certificatePrimeDescentCertToAHVR
      (primeCoalescenceWitnessToCertificate witness) = witness := by
  cases witness
  rfl

@[simp] theorem canonicalCertificateRoundTrip {p : ℕ}
    (cert : Certificate.PrimeDescentCert p) :
    primeCoalescenceWitnessToCertificate
      (certificatePrimeDescentCertToAHVR cert) = cert := by
  cases cert
  rfl

/-- Convert the AHVR global witness generator to the canonical generator. -/
def primeCoalescenceGeneratorToCertificate
    (generator : PrimeCoalescenceCertificateGenerator) :
    Certificate.PrimeDescentGenerator :=
  fun p hp htwo =>
    primeCoalescenceWitnessToCertificate
      (generator.certificate p hp htwo)

/-- Convert the canonical global generator to the AHVR witness generator. -/
def certificatePrimeDescentGeneratorToAHVR
    (generator : Certificate.PrimeDescentGenerator) :
    PrimeCoalescenceCertificateGenerator where
  certificate := fun p hp htwo =>
    certificatePrimeDescentCertToAHVR (generator p hp htwo)

/-- The two proof-carrying global generator interfaces have exactly the same
inhabitance content. -/
theorem nonempty_primeCoalescenceGenerator_iff_certificateGenerator :
    Nonempty PrimeCoalescenceCertificateGenerator ↔
      Nonempty Certificate.PrimeDescentGenerator := by
  constructor
  · rintro ⟨generator⟩
    exact ⟨primeCoalescenceGeneratorToCertificate generator⟩
  · rintro ⟨generator⟩
    exact ⟨certificatePrimeDescentGeneratorToAHVR generator⟩

/-- Convert an AHVR raw payload to the canonical raw payload. -/
def rawPrimeCoalescenceCertToCertificate
    (cert : RawPrimeCoalescenceCert) :
    Certificate.RawPrimeDescentCert where
  q := cert.q
  pSteps := cert.leftSteps
  qSteps := cert.rightSteps

/-- Convert a canonical raw payload to the AHVR raw payload. -/
def certificateRawPrimeDescentCertToAHVR
    (cert : Certificate.RawPrimeDescentCert) :
    RawPrimeCoalescenceCert where
  q := cert.q
  leftSteps := cert.pSteps
  rightSteps := cert.qSteps

@[simp] theorem ahvrRawCertificateRoundTrip
    (cert : RawPrimeCoalescenceCert) :
    certificateRawPrimeDescentCertToAHVR
      (rawPrimeCoalescenceCertToCertificate cert) = cert := by
  cases cert
  rfl

@[simp] theorem canonicalRawCertificateRoundTrip
    (cert : Certificate.RawPrimeDescentCert) :
    rawPrimeCoalescenceCertToCertificate
      (certificateRawPrimeDescentCertToAHVR cert) = cert := by
  cases cert
  rfl

/-- The raw validity predicates are definitionally identical after conversion. -/
theorem validPrimeCoalescenceCert_iff_certificateValid
    (p : ℕ) (cert : RawPrimeCoalescenceCert) :
    validPrimeCoalescenceCert p cert ↔
      (rawPrimeCoalescenceCertToCertificate cert).Valid p := by
  rfl

/-- The executable checkers return exactly the same Boolean result. -/
theorem checkPrimeCoalescenceCert_eq_certificateCheck
    (p : ℕ) (cert : RawPrimeCoalescenceCert) :
    checkPrimeCoalescenceCert p cert =
      (rawPrimeCoalescenceCertToCertificate cert).check p := by
  rfl

/-- Convert the AHVR checked raw stream to the canonical checked stream. -/
def checkedRawPrimeCoalescenceGeneratorToCertificate
    (raw : CheckedRawPrimeCoalescenceGenerator) :
    Certificate.CheckedRawPrimeDescentGenerator where
  cert := fun p hp htwo =>
    rawPrimeCoalescenceCertToCertificate
      (raw.certificate p hp htwo).raw
  checked := by
    intro p hp htwo
    change
      (rawPrimeCoalescenceCertToCertificate
        (raw.certificate p hp htwo).raw).check p = true
    rw [← checkPrimeCoalescenceCert_eq_certificateCheck]
    exact (raw.certificate p hp htwo).checked

/-- Convert the canonical checked raw stream to the AHVR checked stream. -/
def certificateCheckedRawPrimeDescentGeneratorToAHVR
    (raw : Certificate.CheckedRawPrimeDescentGenerator) :
    CheckedRawPrimeCoalescenceGenerator where
  certificate := fun p hp htwo =>
    { raw := certificateRawPrimeDescentCertToAHVR
        (raw.cert p hp htwo)
      checked := by
        change
          checkPrimeCoalescenceCert p
            (certificateRawPrimeDescentCertToAHVR
              (raw.cert p hp htwo)) = true
        rw [checkPrimeCoalescenceCert_eq_certificateCheck]
        simpa using raw.checked p hp htwo }

/-- The canonical proof-carrying descent generator closes prime support. -/
theorem primeSupportCollatz_of_certificatePrimeDescentGenerator
    (generator : Certificate.PrimeDescentGenerator) :
    PrimeSupportCollatz :=
  primeSupportCollatz_of_primeCoalescenceGenerator
    (certificatePrimeDescentGeneratorToAHVR generator)

/-- The canonical Boolean-checked raw stream closes prime support. -/
theorem primeSupportCollatz_of_certificateCheckedRawPrimeDescent
    (raw : Certificate.CheckedRawPrimeDescentGenerator) :
    PrimeSupportCollatz :=
  primeSupportCollatz_of_certificatePrimeDescentGenerator
    raw.toGenerator

/-- The local certificate endpoint is exactly the orbit-minimum Collatz
endpoint. -/
theorem certificatePositiveCollatz_iff_orbitMinimumCollatz :
    Certificate.PositiveCollatz ↔ OrbitMinimumCollatz := by
  constructor
  · intro h n hn
    exact (orbitMinimum_eq_one_iff_reaches_one hn).2 (h n hn)
  · intro h n hn
    exact (orbitMinimum_eq_one_iff_reaches_one hn).1 (h n hn)

/-- Ordinary and canonical certificate Collatz statements are equivalent. -/
theorem publishedOrdinaryCollatz_iff_certificatePositiveCollatz :
    PublishedOrdinaryCollatz ↔ Certificate.PositiveCollatz :=
  publishedOrdinaryCollatz_iff_orbitMinimumCollatz.trans
    certificatePositiveCollatz_iff_orbitMinimumCollatz.symm

/-- The existing complete A-tier certificate system implies ordinary Collatz. -/
theorem PUBLISHED_ORDINARY_COLLATZ_OF_A_TIER_CERTIFICATE_SYSTEM
    (system : Certificate.ATierCertificateSystem) :
    PublishedOrdinaryCollatz :=
  publishedOrdinaryCollatz_iff_certificatePositiveCollatz.2
    (COLLATZ_A_TIER_CERTIFICATE_SOUNDNESS system)

/-- The Boolean-checked complete A-tier system also implies ordinary Collatz. -/
theorem PUBLISHED_ORDINARY_COLLATZ_OF_A_TIER_RAW_CERTIFICATE_SYSTEM
    (system : Certificate.CheckedRawATierCertificateSystem) :
    PublishedOrdinaryCollatz :=
  publishedOrdinaryCollatz_iff_certificatePositiveCollatz.2
    (COLLATZ_A_TIER_RAW_CERTIFICATE_SOUNDNESS system)

/-- Under Mazur and AHVR total variation, the canonical descent half alone
implies ordinary Collatz; the basin generator is not needed on this route. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_PRIME_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (generator : Certificate.PrimeDescentGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
    hMazur hVariance
    (certificatePrimeDescentGeneratorToAHVR generator)

/-- Boolean-checked canonical descent stream version. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_CHECKED_RAW_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (raw : Certificate.CheckedRawPrimeDescentGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_PRIME_DESCENT
    hMazur hVariance raw.toGenerator

/-- The descent component of an A-tier system is sufficient on the
Mazur/AHVR route. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_A_TIER_DESCENT_COMPONENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (system : Certificate.ATierCertificateSystem) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_PRIME_DESCENT
    hMazur hVariance system.descent

/-- Conversely, an AHVR proof-carrying prime generator can be used directly by
the existing unconditional A-tier kernel once a basin generator is supplied. -/
theorem COLLATZ_A_TIER_OF_BASIN_AND_AHVR_PRIME_COALESCENCE
    (basin : Certificate.BasinPrimeGenerator)
    (generator : PrimeCoalescenceCertificateGenerator) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT basin
    (primeCoalescenceGeneratorToCertificate generator)

/-- Principal-sharp form using the canonical certificate generator. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_PRIME_DESCENT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (generator : Certificate.PrimeDescentGenerator) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CERTIFICATE_PRIME_DESCENT
    hMazur (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks) generator

end AttackOnCollatz
