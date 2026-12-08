import AttackOnCollatz.AHVRSupportFrontierAPrimePredecessorCount27

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-!
# Logarithmic prime-predecessor response

This is the finite AHVRPNT-facing response attached to one bad predecessor
basin. It sums `log p` over prime predecessors in a tail window. Since every
prime has strictly positive logarithm, positivity is exactly nonemptiness of
the corresponding finite prime-predecessor support.
-/

/-- Logarithmic prime mass in one predecessor tail window. -/
noncomputable def primePredecessorTailLogMass27
    (c X₀ X : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc X₀ X,
    if Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
      then Real.log (p : ℝ) else 0

/-- Every summand is nonnegative. -/
theorem primePredecessorTailLogMass27_term_nonneg
    (c p : ℕ) :
    0 ≤ if Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
      then Real.log (p : ℝ) else 0 := by
  by_cases h : Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
  · simp only [h, if_true]
    exact Real.log_nonneg (by
      exact_mod_cast h.1.two_le)
  · simp [h]

/-- A positive logarithmic response contains a prime predecessor. -/
theorem primePredecessorTailCount27_pos_of_logMass_pos
    {c X₀ X : ℕ}
    (hMass : 0 < primePredecessorTailLogMass27 c X₀ X) :
    0 < primePredecessorTailCount27 c X₀ X := by
  by_contra hCount
  have hNo : ¬ ∃ p : ℕ, X₀ ≤ p ∧ p ≤ X ∧ Nat.Prime p ∧
      CollatzHypothesisDischarge.Predecessor c p := by
    intro hExists
    exact hCount ((primePredecessorTailCount27_pos_iff c X₀ X).2 hExists)
  have hZero : primePredecessorTailLogMass27 c X₀ X = 0 := by
    unfold primePredecessorTailLogMass27
    apply Finset.sum_eq_zero
    intro p hp
    have hpBounds := Finset.mem_Icc.mp hp
    by_cases h : Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
    · exact False.elim (hNo ⟨p, hpBounds.1, hpBounds.2, h.1, h.2⟩)
    · simp [h]
  rw [hZero] at hMass
  exact (lt_irrefl 0) hMass

/-- A nonempty prime-predecessor window has positive logarithmic response. -/
theorem primePredecessorTailLogMass27_pos_of_count_pos
    {c X₀ X : ℕ}
    (hCount : 0 < primePredecessorTailCount27 c X₀ X) :
    0 < primePredecessorTailLogMass27 c X₀ X := by
  obtain ⟨p, hpLower, hpUpper, hpPrime, hpPred⟩ :=
    (primePredecessorTailCount27_pos_iff c X₀ X).1 hCount
  have hpMem : p ∈ Finset.Icc X₀ X := Finset.mem_Icc.mpr ⟨hpLower, hpUpper⟩
  have hpLog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hpPrime.one_lt)
  have hTerm :
      (if Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
        then Real.log (p : ℝ) else 0) = Real.log (p : ℝ) := by
    simp [hpPrime, hpPred]
  have hLe :
      (if Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p
        then Real.log (p : ℝ) else 0) ≤
      primePredecessorTailLogMass27 c X₀ X := by
    unfold primePredecessorTailLogMass27
    apply Finset.single_le_sum
    · intro q hq
      exact primePredecessorTailLogMass27_term_nonneg c q
    · exact hpMem
  rw [hTerm] at hLe
  exact hpLog.trans_le hLe

/-- Exact positivity equivalence between logarithmic response and finite count. -/
theorem PRIME_PREDECESSOR_TAIL_LOG_MASS_POS_IFF_COUNT_POS_27
    (c X₀ X : ℕ) :
    0 < primePredecessorTailLogMass27 c X₀ X ↔
      0 < primePredecessorTailCount27 c X₀ X :=
  ⟨primePredecessorTailCount27_pos_of_logMass_pos,
    primePredecessorTailLogMass27_pos_of_count_pos⟩

/-- Cofinal positivity of the logarithmic prime-predecessor response. -/
def EligibleBadBasinPrimeTailLogMassCofinal27 : Prop :=
  ∀ c : ℕ,
    CollatzHypothesisDischarge.Bad c → c % 3 ≠ 0 →
      ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        0 < primePredecessorTailLogMass27 c X₀ X

/-- The logarithmic response target is exactly the finite prime-tail count
target. -/
theorem ELIGIBLE_BAD_BASIN_PRIME_LOG_MASS_COFINAL_IFF_TAIL_COUNT_27 :
    EligibleBadBasinPrimeTailLogMassCofinal27 ↔
      EligibleBadBasinPrimeTailCountCofinal27 := by
  constructor
  · intro hMass c hc hc3 X₀
    obtain ⟨X, hX, hPos⟩ := hMass c hc hc3 X₀
    exact ⟨X, hX,
      (PRIME_PREDECESSOR_TAIL_LOG_MASS_POS_IFF_COUNT_POS_27 c X₀ X).1 hPos⟩
  · intro hCount c hc hc3 X₀
    obtain ⟨X, hX, hPos⟩ := hCount c hc hc3 X₀
    exact ⟨X, hX,
      (PRIME_PREDECESSOR_TAIL_LOG_MASS_POS_IFF_COUNT_POS_27 c X₀ X).2 hPos⟩

/-- Cofinal positive logarithmic prime mass supplies the one-way receiver. -/
theorem ahvrpntMazurPrimeSupportReceiver27_of_primeLogMass
    (hMass : EligibleBadBasinPrimeTailLogMassCofinal27) :
    AHVRPNTMazurPrimeSupportReceiver27 :=
  ahvrpntMazurPrimeSupportReceiver27_of_primeTailCounts
    (ELIGIBLE_BAD_BASIN_PRIME_LOG_MASS_COFINAL_IFF_TAIL_COUNT_27.1 hMass)

/-- AHVRPNT logarithmic response plus cofinal generated checks implies full
Collatz. -/
theorem COLLATZ_OF_PRIME_LOG_MASS_AND_COFINAL_GENERATED_CHECKS_27
    (hMass : EligibleBadBasinPrimeTailLogMassCofinal27)
    (hChecks : CofinalGeneratedPrimeBatchChecks27) :
    CollatzConjecture :=
  COLLATZ_OF_PRIME_TAIL_COUNTS_AND_COFINAL_GENERATED_CHECKS_27
    (ELIGIBLE_BAD_BASIN_PRIME_LOG_MASS_COFINAL_IFF_TAIL_COUNT_27.1 hMass)
    hChecks

end AttackOnCollatz
