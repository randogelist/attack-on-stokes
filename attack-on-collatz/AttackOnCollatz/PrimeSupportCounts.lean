import AttackOnCollatz.ClosureJunction

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- Finite primes up to `X` whose shortcut orbit reaches `a` within `T` steps. -/
noncomputable def basinPrimeSupportSet (a X T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (fun p =>
    Nat.Prime p ∧
      ∃ s ∈ Finset.range (T + 1), iterate s p = a)

/-- Executable finite count underlying the AHVR/Mazur basin-prime interface. -/
noncomputable def basinPrimeCount (a X T : ℕ) : ℕ :=
  (basinPrimeSupportSet a X T).card

/-- One positive finite basin-prime count, with both cutoffs explicit. -/
structure BasinPrimeCountCert (a : ℕ) where
  cutoff : ℕ
  horizon : ℕ
  positive : 0 < basinPrimeCount a cutoff horizon

/-- A positive finite basin count proves that the proof-carrying basin-prime
certificate type is nonempty. -/
theorem BasinPrimeCountCert.basinPrimeCertNonempty {a : ℕ}
    (cert : BasinPrimeCountCert a) : Nonempty (BasinPrimeCert a) := by
  classical
  have hpos :
      0 < (basinPrimeSupportSet a cert.cutoff cert.horizon).card := by
    simpa [basinPrimeCount] using cert.positive
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hpdata :
      p ∈ Finset.range (cert.cutoff + 1) ∧
        Nat.Prime p ∧
          ∃ s ∈ Finset.range (cert.horizon + 1), iterate s p = a := by
    simpa [basinPrimeSupportSet] using hp
  obtain ⟨_hpCutoff, hpPrime, s, _hsHorizon, hhit⟩ := hpdata
  exact ⟨⟨p, hpPrime, s, hhit⟩⟩

/-- Choose one checked basin-prime certificate after finite positivity has
established its existence. -/
noncomputable def BasinPrimeCountCert.toBasinPrimeCert {a : ℕ}
    (cert : BasinPrimeCountCert a) : BasinPrimeCert a :=
  Classical.choice cert.basinPrimeCertNonempty

/-- Pointwise positivity of a finite prime count in every admissible backward
basin. This is the exact arithmetic output an AHVRPNT-style lower bound must
supply for the basin branch. -/
def BasinPrimeCountPositivity : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 →
    ∃ X T : ℕ, 0 < basinPrimeCount a X T

/-- Finite basin-count positivity supplies the bare basin-prime support
statement. -/
theorem BasinPrimeCountPositivity.toSupport
    (countPositive : BasinPrimeCountPositivity) : BasinPrimeSupport := by
  intro a ha hthree
  obtain ⟨X, T, hpos⟩ := countPositive a ha hthree
  let cert : BasinPrimeCountCert a :=
    ⟨X, T, hpos⟩
  let witness : BasinPrimeCert a := cert.toBasinPrimeCert
  exact ⟨witness.p, witness.prime_p, witness.steps, witness.hit⟩

/-- Conversely, one basin-prime witness gives a positive singleton finite
count. -/
theorem BasinPrimeSupport.toCountPositivity
    (support : BasinPrimeSupport) : BasinPrimeCountPositivity := by
  intro a ha hthree
  obtain ⟨p, hpPrime, s, hhit⟩ := support a ha hthree
  refine ⟨p, s, ?_⟩
  unfold basinPrimeCount
  apply Finset.card_pos.mpr
  refine ⟨p, ?_⟩
  unfold basinPrimeSupportSet
  apply Finset.mem_filter.mpr
  refine ⟨by simp, ?_⟩
  exact ⟨hpPrime, s, by simp, hhit⟩

/-- The finite count formulation is exactly equivalent to pointwise basin-prime
support. Its value is that any analytic lower bound may target a concrete
natural-number count. -/
theorem basinPrimeCountPositivity_iff_basinPrimeSupport :
    BasinPrimeCountPositivity ↔ BasinPrimeSupport :=
  ⟨BasinPrimeCountPositivity.toSupport,
    BasinPrimeSupport.toCountPositivity⟩

/-- Finite smaller primes up to `X` whose orbit coalesces with the orbit of `p`
within the common horizon `T`. -/
noncomputable def primeDescentSupportSet (p X T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (fun q =>
    Nat.Prime q ∧ q < p ∧
      ∃ r ∈ Finset.range (T + 1),
        ∃ s ∈ Finset.range (T + 1),
          iterate r p = iterate s q)

/-- Executable finite count of strict smaller-prime coalescence witnesses. -/
noncomputable def primeDescentCount (p X T : ℕ) : ℕ :=
  (primeDescentSupportSet p X T).card

/-- One positive finite strict-prime-descent count. -/
structure PrimeDescentCountCert (p : ℕ) where
  cutoff : ℕ
  horizon : ℕ
  positive : 0 < primeDescentCount p cutoff horizon

/-- Positive finite coalescence count proves nonemptiness of the exact strict
prime-descent certificate type. -/
theorem PrimeDescentCountCert.primeDescentCertNonempty {p : ℕ}
    (cert : PrimeDescentCountCert p) : Nonempty (PrimeDescentCert p) := by
  classical
  have hpos :
      0 < (primeDescentSupportSet p cert.cutoff cert.horizon).card := by
    simpa [primeDescentCount] using cert.positive
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have hqdata :
      q ∈ Finset.range (cert.cutoff + 1) ∧
        Nat.Prime q ∧ q < p ∧
          ∃ r ∈ Finset.range (cert.horizon + 1),
            ∃ s ∈ Finset.range (cert.horizon + 1),
              iterate r p = iterate s q := by
    simpa [primeDescentSupportSet] using hq
  obtain ⟨_hqCutoff, hqPrime, hqLt, r, _hrHorizon,
    s, _hsHorizon, hmeet⟩ := hqdata
  exact ⟨⟨q, hqPrime, hqLt, r, s, hmeet⟩⟩

/-- Choose one strict prime-descent certificate after finite positivity has
proved its existence. -/
noncomputable def PrimeDescentCountCert.toPrimeDescentCert {p : ℕ}
    (cert : PrimeDescentCountCert p) : PrimeDescentCert p :=
  Classical.choice cert.primeDescentCertNonempty

/-- Pointwise positivity of the finite smaller-prime coalescence count for every
prime above the base prime. -/
def PrimeDescentCountPositivity : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    ∃ X T : ℕ, 0 < primeDescentCount p X T

/-- Count positivity proves nonemptiness of strict prime descent for each
individual prime. -/
theorem PrimeDescentCountPositivity.descentNonempty
    (countPositive : PrimeDescentCountPositivity)
    (p : ℕ) (hp : Nat.Prime p) (htwo : 2 < p) :
    Nonempty (PrimeDescentCert p) := by
  obtain ⟨X, T, hpos⟩ := countPositive p hp htwo
  exact (PrimeDescentCountCert.mk X T hpos).primeDescentCertNonempty

/-- Choose the global strict-prime-descent generator after pointwise finite
positivity has established every required witness. -/
noncomputable def PrimeDescentCountPositivity.toGenerator
    (countPositive : PrimeDescentCountPositivity) : PrimeDescentGenerator :=
  fun p hp htwo =>
    Classical.choice (countPositive.descentNonempty p hp htwo)

/-- Conversely, every proof-carrying strict prime-descent generator gives a
positive finite count by choosing cutoffs around its witness. -/
theorem PrimeDescentGenerator.toCountPositivity
    (generator : PrimeDescentGenerator) : PrimeDescentCountPositivity := by
  intro p hp htwo
  let cert := generator p hp htwo
  refine ⟨cert.q, max cert.pSteps cert.qSteps, ?_⟩
  unfold primeDescentCount
  apply Finset.card_pos.mpr
  refine ⟨cert.q, ?_⟩
  unfold primeDescentSupportSet
  apply Finset.mem_filter.mpr
  refine ⟨by simp, ?_⟩
  refine ⟨cert.prime_q, cert.smaller, cert.pSteps, ?_, cert.qSteps, ?_, cert.meet⟩
  · simp only [Finset.mem_range]
    omega
  · simp only [Finset.mem_range]
    omega

/-- The finite coalescence-count formulation is exactly equivalent to existence
of the strict prime-descent generator. -/
theorem primeDescentCountPositivity_iff_primeDescentGenerator :
    PrimeDescentCountPositivity ↔ Nonempty PrimeDescentGenerator := by
  constructor
  · intro countPositive
    exact ⟨countPositive.toGenerator⟩
  · rintro ⟨generator⟩
    exact generator.toCountPositivity

end Certificate

/-- Two pointwise positive finite prime counts suffice for positive Collatz:
one count finds a prime in every admissible backward basin; the other finds a
strictly smaller prime coalescing with every prime above two. -/
theorem COLLATZ_FROM_TWO_FINITE_PRIME_COUNT_POSITIVITY
    (basin : Certificate.BasinPrimeCountPositivity)
    (descent : Certificate.PrimeDescentCountPositivity) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_TWO_PRIME_SUPPORT_STATEMENTS
    basin.toSupport
    descent.toGenerator.toDescendingUnsupportedPrimeSupport

/-- Frozen A-Tier receiving theorem for an AHVRPNT-style finite-count attack.
It is conditional on both count-positivity statements. -/
theorem COLLATZ_A_TIER_TWO_FINITE_PRIME_COUNT_CLOSURE
    (basin : Certificate.BasinPrimeCountPositivity)
    (descent : Certificate.PrimeDescentCountPositivity) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_TWO_FINITE_PRIME_COUNT_POSITIVITY basin descent

end AttackOnCollatz
