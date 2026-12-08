import AttackOnCollatz.CertificateClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- Exact arithmetic support statement behind the AHVR/Mazur basin interface:
every positive target outside `0 mod 3` is hit by the forward orbit of a prime. -/
def BasinPrimeSupport : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 →
    ∃ p : ℕ, Nat.Prime p ∧ ∃ steps : ℕ, iterate steps p = a

/-- A single prime witness yields a nonempty finite selector-window type: use
the singleton containing that prime and let Lean recheck primality and the
exact path. The conclusion is kept in `Prop` so existential elimination is
constructively valid. -/
theorem BasinPrimeSupport.windowNonempty
    (support : BasinPrimeSupport) (a : ℕ)
    (ha : 0 < a) (hthree : a % 3 ≠ 0) :
    Nonempty (BasinPrimeWindowCert a) := by
  obtain ⟨p, hp, steps, hhit⟩ := support a ha hthree
  refine ⟨{
    candidates := {p}
    steps := fun _ => steps
    supported := ?_
    positivePrimeCount := ?_
  }⟩
  · intro n hn
    have hnp : n = p := by simpa using hn
    subst n
    exact hhit
  · simp [hp]

/-- Choose the singleton finite window only after its existence has been proved
inside `Prop`. -/
noncomputable def BasinPrimeSupport.toWindowGenerator
    (support : BasinPrimeSupport) : BasinPrimeWindowGenerator :=
  fun a ha hthree =>
    Classical.choice (support.windowNonempty a ha hthree)

/-- Forget the finite window and retain only the prime-support proposition. -/
def BasinPrimeWindowGenerator.toSupport
    (generator : BasinPrimeWindowGenerator) : BasinPrimeSupport :=
  fun a ha hthree => by
    let cert := (generator a ha hthree).toBasinPrimeCert
    exact ⟨cert.p, cert.prime_p, cert.steps, cert.hit⟩

/-- The finite-window AHVR input and the bare basin-prime support statement
have the same logical strength. The window representation is useful because
its finite claims can be checked directly. -/
theorem basinPrimeSupport_iff_effectiveAHVRPNTBasinPrime :
    BasinPrimeSupport ↔ Nonempty EffectiveAHVRPNTBasinPrime := by
  constructor
  · intro support
    exact ⟨support.toWindowGenerator⟩
  · rintro ⟨generator⟩
    exact generator.toSupport

/-- A prime is unsupported when no strict smaller-prime coalescence certificate
has yet been supplied for it. -/
def UnsupportedPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ 2 < p ∧ ¬ Nonempty (PrimeDescentCert p)

/-- Prime-support descent: every unsupported prime would force a strictly
smaller unsupported prime. Well-foundedness of the naturals then makes the
unsupported support empty. -/
def DescendingUnsupportedPrimeSupport : Prop :=
  ∀ p : ℕ, UnsupportedPrime p →
    ∃ q : ℕ, UnsupportedPrime q ∧ q < p

/-- A strictly descending unsupported-prime support is empty. -/
theorem DescendingUnsupportedPrimeSupport.noUnsupportedPrime
    (support : DescendingUnsupportedPrimeSupport) :
    ∀ p : ℕ, ¬ UnsupportedPrime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      obtain ⟨q, hq, hlt⟩ := support p hp
      exact ih q hlt hq

/-- Empty unsupported support gives existence of a strict prime-descent
certificate for every prime above two. -/
theorem DescendingUnsupportedPrimeSupport.descentNonempty
    (support : DescendingUnsupportedPrimeSupport)
    (p : ℕ) (hp : Nat.Prime p) (htwo : 2 < p) :
    Nonempty (PrimeDescentCert p) := by
  classical
  by_contra hnone
  exact (support.noUnsupportedPrime p) ⟨hp, htwo, hnone⟩

/-- Choose one strict prime-descent witness after well-founded support
elimination has established its existence. -/
noncomputable def DescendingUnsupportedPrimeSupport.toPrimeDescentGenerator
    (support : DescendingUnsupportedPrimeSupport) : PrimeDescentGenerator :=
  fun p hp htwo =>
    Classical.choice (support.descentNonempty p hp htwo)

/-- A supplied prime-descent generator makes the unsupported support empty,
so the descending-support condition holds vacuously. -/
def PrimeDescentGenerator.toDescendingUnsupportedPrimeSupport
    (generator : PrimeDescentGenerator) :
    DescendingUnsupportedPrimeSupport :=
  fun p hp => by
    exact (hp.2.2 ⟨generator p hp.1 hp.2.1⟩).elim

/-- The descending-support statement is an exact proposition-level form of
the strict prime-descent generator obligation. -/
theorem descendingUnsupportedPrimeSupport_iff_primeDescentGenerator :
    DescendingUnsupportedPrimeSupport ↔ Nonempty PrimeDescentGenerator := by
  constructor
  · intro support
    exact ⟨support.toPrimeDescentGenerator⟩
  · rintro ⟨generator⟩
    exact generator.toDescendingUnsupportedPrimeSupport

end Certificate

/-- AHVR basin windows plus descending unsupported-prime support imply the
positive Collatz statement. -/
theorem COLLATZ_FROM_EFFECTIVE_AHVRPNT_AND_DESCENDING_UNSUPPORTED_PRIME_SUPPORT
    (ahvr : Certificate.EffectiveAHVRPNTBasinPrime)
    (support : Certificate.DescendingUnsupportedPrimeSupport) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_EFFECTIVE_AHVR_BASIN_AND_STRICT_PRIME_DESCENT
    ahvr support.toPrimeDescentGenerator

/-- Two explicit prime-support statements suffice: prime support in every
admissible backward basin and strict descent of the unsupported-prime support. -/
theorem COLLATZ_FROM_TWO_PRIME_SUPPORT_STATEMENTS
    (basin : Certificate.BasinPrimeSupport)
    (support : Certificate.DescendingUnsupportedPrimeSupport) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_EFFECTIVE_AHVRPNT_AND_DESCENDING_UNSUPPORTED_PRIME_SUPPORT
    basin.toWindowGenerator support

/-- Frozen A-Tier receiving theorem for the prime-support reduction. It is
conditional on both support statements and does not prove either one. -/
theorem COLLATZ_A_TIER_PRIME_SUPPORT_CLOSURE
    (basin : Certificate.BasinPrimeSupport)
    (support : Certificate.DescendingUnsupportedPrimeSupport) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_TWO_PRIME_SUPPORT_STATEMENTS basin support

end AttackOnCollatz
