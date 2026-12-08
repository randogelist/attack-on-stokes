import AttackOnCollatz.AHVRSupportFrontierAPrimePredecessorReceiver27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Prime-tail counting form of the AHVRPNT predecessor target

For one target `c`, the finite count below records primes in `[X₀, X]` whose
ordinary Collatz orbit reaches `c`.  Positivity in some finite upper window for
every lower cutoff is exactly cofinal prime-predecessor support.
-/

/-- Finite prime predecessors of `c` in one closed interval. -/
noncomputable def primePredecessorTailSet27
    (c X₀ X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc X₀ X).filter fun p =>
    Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p

/-- Number of prime predecessors in one tail window. -/
def primePredecessorTailCount27 (c X₀ X : ℕ) : ℕ :=
  (primePredecessorTailSet27 c X₀ X).card

/-- Positive count is exactly existence of one prime predecessor in the
specified interval. -/
theorem primePredecessorTailCount27_pos_iff
    (c X₀ X : ℕ) :
    0 < primePredecessorTailCount27 c X₀ X ↔
      ∃ p : ℕ, X₀ ≤ p ∧ p ≤ X ∧ Nat.Prime p ∧
        CollatzHypothesisDischarge.Predecessor c p := by
  classical
  simp [primePredecessorTailCount27, primePredecessorTailSet27,
    Finset.card_pos]

/-- Every eligible bad basin has a positive prime-predecessor count in some
finite window above each requested lower cutoff. -/
def EligibleBadBasinPrimeTailCountCofinal27 : Prop :=
  ∀ c : ℕ,
    CollatzHypothesisDischarge.Bad c → c % 3 ≠ 0 →
      ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        0 < primePredecessorTailCount27 c X₀ X

/-- Cofinal prime-tail count is exactly cofinal prime-predecessor support. -/
theorem ELIGIBLE_BAD_BASIN_PRIME_TAIL_COUNT_COFINAL_IFF_PRIME_PREDECESSORS_27 :
    EligibleBadBasinPrimeTailCountCofinal27 ↔
      EligibleBadBasinHasCofinalPrimePredecessors27 := by
  constructor
  · intro hCount c hc hc3 X₀
    obtain ⟨X, hX, hPos⟩ := hCount c hc hc3 X₀
    obtain ⟨p, hpLower, _hpUpper, hpPrime, hpPred⟩ :=
      (primePredecessorTailCount27_pos_iff c X₀ X).1 hPos
    exact ⟨p, hpLower, hpPrime, hpPred⟩
  · intro hPrime c hc hc3 X₀
    obtain ⟨p, hpLower, hpPrime, hpPred⟩ := hPrime c hc hc3 X₀
    refine ⟨p, hpLower, ?_⟩
    exact (primePredecessorTailCount27_pos_iff c X₀ p).2
      ⟨p, hpLower, le_rfl, hpPrime, hpPred⟩

/-- Positive prime-tail counts in every eligible bad basin supply the exact
one-way prime-support receiver. -/
theorem ahvrpntMazurPrimeSupportReceiver27_of_primeTailCounts
    (hCount : EligibleBadBasinPrimeTailCountCofinal27) :
    AHVRPNTMazurPrimeSupportReceiver27 :=
  ahvrpntMazurPrimeSupportReceiver27_of_cofinalPrimePredecessors
    (ELIGIBLE_BAD_BASIN_PRIME_TAIL_COUNT_COFINAL_IFF_PRIME_PREDECESSORS_27.1
      hCount)

/-- Prime-tail counts plus cofinal generated checks imply full Collatz. -/
theorem COLLATZ_OF_PRIME_TAIL_COUNTS_AND_COFINAL_GENERATED_CHECKS_27
    (hCount : EligibleBadBasinPrimeTailCountCofinal27)
    (hChecks : CofinalGeneratedPrimeBatchChecks27) :
    CollatzConjecture :=
  COLLATZ_OF_COFINAL_PRIME_PREDECESSORS_AND_COFINAL_GENERATED_CHECKS_27
    (ELIGIBLE_BAD_BASIN_PRIME_TAIL_COUNT_COFINAL_IFF_PRIME_PREDECESSORS_27.1
      hCount)
    hChecks

end AttackOnCollatz
