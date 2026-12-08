import AttackOnCollatz.CertificateSpine

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- A finite selector window proving that at least one prime lies in the
predecessor basin of `a`.

The analytic AHVR/Mazur branch is expected to construct such a window by
proving `positivePrimeCount`. Once the finite object exists, extraction of an
actual prime and an exact orbit witness is elementary and independent of all
asymptotic estimates. -/
structure BasinPrimeWindowCert (a : ℕ) where
  candidates : Finset ℕ
  steps : ℕ → ℕ
  supported :
    ∀ n, n ∈ candidates → iterate (steps n) n = a
  positivePrimeCount :
    0 < (candidates.filter Nat.Prime).card

/-- Positive finite prime mass proves that the type of proof-carrying basin
prime certificates is nonempty. The conclusion remains in `Prop`, allowing
safe elimination of the finite nonemptiness witness. -/
theorem BasinPrimeWindowCert.basinPrimeCertNonempty {a : ℕ}
    (cert : BasinPrimeWindowCert a) : Nonempty (BasinPrimeCert a) := by
  have hnonempty : (cert.candidates.filter Nat.Prime).Nonempty :=
    Finset.card_pos.mp cert.positivePrimeCount
  obtain ⟨p, hp⟩ := hnonempty
  have hpdata := Finset.mem_filter.mp hp
  exact
    ⟨⟨p, hpdata.2, cert.steps p, cert.support p hpdata.1⟩⟩

/-- Choose one explicit certified basin prime only after its existence has been
proved. -/
noncomputable def BasinPrimeWindowCert.toBasinPrimeCert {a : ℕ}
    (cert : BasinPrimeWindowCert a) : BasinPrimeCert a :=
  Classical.choice cert.basinPrimeCertNonempty

/-- Constructive target for an effective AHVRPNT basin-prime theorem. The
output is finite data, not merely a positive-density or liminf assertion. -/
def BasinPrimeWindowGenerator : Type :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → BasinPrimeWindowCert a

/-- Frozen project name for the constructive AHVR obligation. -/
abbrev EffectiveAHVRPNTBasinPrime : Type :=
  BasinPrimeWindowGenerator

/-- Forget the finite selector window after extracting its certified prime. -/
noncomputable def BasinPrimeWindowGenerator.toBasinPrimeGenerator
    (generator : BasinPrimeWindowGenerator) : BasinPrimeGenerator :=
  fun a ha hthree =>
    (generator a ha hthree).toBasinPrimeCert

end Certificate

/-- Effective AHVR selector windows can be used directly by the original
strict-prime-descent certificate spine. -/
theorem COLLATZ_FROM_EFFECTIVE_AHVR_BASIN_AND_STRICT_PRIME_DESCENT
    (ahvr : Certificate.EffectiveAHVRPNTBasinPrime)
    (descent : Certificate.PrimeDescentGenerator) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT
    (Certificate.BasinPrimeWindowGenerator.toBasinPrimeGenerator ahvr)
    descent

end AttackOnCollatz
