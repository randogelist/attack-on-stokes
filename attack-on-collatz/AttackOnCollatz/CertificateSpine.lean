import AttackOnCollatz.CertificateCheckers

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- Complete proof-carrying input expected by the certificate soundness kernel. -/
structure ATierCertificateSystem where
  basin : BasinPrimeGenerator
  descent : PrimeDescentGenerator

/-- Data-oriented front door: the external generators may be untrusted, while
the supplied checker equations are consumed by the proof kernel. -/
structure CheckedRawATierCertificateSystem where
  basin : CheckedRawBasinPrimeGenerator
  descent : CheckedRawPrimeDescentGenerator

def CheckedRawATierCertificateSystem.toCertificateSystem
    (raw : CheckedRawATierCertificateSystem) : ATierCertificateSystem where
  basin := raw.basin.toGenerator
  descent := raw.descent.toGenerator

/-- Strong induction on the prime label. The descent certificate need only
coalesce with a strictly smaller prime; it need not hit that prime directly. -/
theorem allPrimesReachOne (descent : PrimeDescentGenerator) :
    ∀ p : ℕ, Nat.Prime p → ReachesOne p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      by_cases htwo : p = 2
      · subst p
        exact reachesOne_two
      · have hpge : 2 ≤ p := hp.two_le
        have hpgt : 2 < p := by omega
        obtain ⟨q, hqPrime, hqLt, r, s, hmeet⟩ :=
          descent p hp hpgt
        have hqOne : ReachesOne q :=
          ih q hqLt hqPrime
        exact reachesOne_of_coalesces_left ⟨r, s, hmeet⟩ hqOne

theorem basinPrimeCert_sound
    (allPrime : ∀ p : ℕ, Nat.Prime p → ReachesOne p)
    {a : ℕ} (cert : BasinPrimeCert a) : ReachesOne a := by
  have hpOne : ReachesOne cert.p :=
    allPrime cert.p cert.prime_p
  have htail : ReachesOne (iterate cert.steps cert.p) :=
    reachesOne_iterate hpOne cert.steps
  rw [cert.hit] at htail
  exact htail

/-- The certificate kernel: every positive input escapes `0 mod 3`; an
effective basin certificate links that tail to a prime; strict prime descent
then closes all primes by well-founded induction. -/
theorem certificateSystem_sound
    (system : ATierCertificateSystem) : PositiveCollatz := by
  intro n hn
  obtain ⟨t, htPos, htThree⟩ :=
    threeEscapeGenerator n hn
  have allPrime : ∀ p : ℕ, Nat.Prime p → ReachesOne p :=
    allPrimesReachOne system.descent
  have htail : ReachesOne (iterate t n) :=
    basinPrimeCert_sound allPrime
      (system.basin (iterate t n) htPos htThree)
  exact reaches_trans (reaches_of_iterate t n) htail

theorem checkedRawCertificateSystem_sound
    (raw : CheckedRawATierCertificateSystem) : PositiveCollatz :=
  certificateSystem_sound raw.toCertificateSystem

end Certificate

/-- Root soundness endpoint for the proof-carrying Collatz certificate system.
This theorem proves only soundness: it does not construct either global
generator. -/
theorem COLLATZ_A_TIER_CERTIFICATE_SOUNDNESS
    (system : Certificate.ATierCertificateSystem) :
    Certificate.PositiveCollatz :=
  Certificate.certificateSystem_sound system

/-- Data-oriented root endpoint using Boolean-checked raw witnesses. -/
theorem COLLATZ_A_TIER_RAW_CERTIFICATE_SOUNDNESS
    (system : Certificate.CheckedRawATierCertificateSystem) :
    Certificate.PositiveCollatz :=
  Certificate.checkedRawCertificateSystem_sound system

/-- Expanded two-input form used by the AHVR basin and prime-support branches. -/
theorem COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT
    (basin : Certificate.BasinPrimeGenerator)
    (descent : Certificate.PrimeDescentGenerator) :
    Certificate.PositiveCollatz :=
  COLLATZ_A_TIER_CERTIFICATE_SOUNDNESS ⟨basin, descent⟩

/-- Direct-hit specialization for generators that emit a literal smaller prime
on each prime orbit. -/
theorem COLLATZ_FROM_BASIN_PRIMES_AND_DIRECT_PRIME_DESCENT
    (basin : Certificate.BasinPrimeGenerator)
    (descent : Certificate.DirectPrimeDescentGenerator) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT basin
    descent.toPrimeDescentGenerator

end AttackOnCollatz
