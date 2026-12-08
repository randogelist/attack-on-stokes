import AttackOnCollatz.AHVRSupportFrontierAExchange27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedAHVR27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedCofinal27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact prime-predecessor support target

The one-way AHVRPNT/Mazur receiver has a concrete arithmetic sufficient
condition: every eligible bad target has at least one prime predecessor. If
all prime starts reach one, such a predecessor cannot belong to a bad basin.

The cofinal form below is the natural analytic target: every eligible bad basin
contains arbitrarily large prime predecessors.
-/

/-- Every bad target to which the fixed-target density theorem applies has a
prime predecessor. -/
def EligibleBadBasinHasPrimePredecessor27 : Prop :=
  ∀ c : ℕ,
    CollatzHypothesisDischarge.Bad c → c % 3 ≠ 0 →
      ∃ p : ℕ, Nat.Prime p ∧ CollatzHypothesisDischarge.Predecessor c p

/-- Every eligible bad basin contains arbitrarily large prime predecessors. -/
def EligibleBadBasinHasCofinalPrimePredecessors27 : Prop :=
  ∀ c : ℕ,
    CollatzHypothesisDischarge.Bad c → c % 3 ≠ 0 →
      ∀ X₀ : ℕ, ∃ p : ℕ, X₀ ≤ p ∧ Nat.Prime p ∧
        CollatzHypothesisDischarge.Predecessor c p

/-- Cofinal prime support implies nonempty prime support. -/
theorem eligibleBadBasinHasPrimePredecessor27_of_cofinal
    (hCofinal : EligibleBadBasinHasCofinalPrimePredecessors27) :
    EligibleBadBasinHasPrimePredecessor27 := by
  intro c hc hc3
  obtain ⟨p, _hp0, hpPrime, hpPred⟩ := hCofinal c hc hc3 0
  exact ⟨p, hpPrime, hpPred⟩

/-- Prime support in every eligible bad predecessor basin supplies the exact
one-way receiver from prime-start convergence to full Collatz. -/
theorem ahvrpntMazurPrimeSupportReceiver27_of_primePredecessorSupport
    (hSupport : EligibleBadBasinHasPrimePredecessor27) :
    AHVRPNTMazurPrimeSupportReceiver27 := by
  unfold AHVRPNTMazurPrimeSupportReceiver27
  intro hPrime
  intro n hn
  by_contra hBadRoot
  have hBad : CollatzHypothesisDischarge.Bad n :=
    (frontierABad_iff_rootBad n).2 ⟨hn, hBadRoot⟩
  obtain ⟨c, hc, hc3⟩ :=
    CollatzHypothesisDischarge.BAD_HAS_ELIGIBLE_TARGET n hBad
  obtain ⟨p, hpPrime, hpPred⟩ := hSupport c hc hc3
  have hpBad : CollatzHypothesisDischarge.Bad p :=
    CollatzHypothesisDischarge.PREDECESSORS_OF_BAD_ARE_BAD hc hpPred
  have hpRootGood : ReachesOne p := hPrime p hpPrime
  have hpGood : CollatzHypothesisDischarge.Good p :=
    (frontierAGood_iff_rootReachesOne p).2 hpRootGood
  exact hpBad.2 hpGood

/-- Cofinal prime predecessors supply the receiver. -/
theorem ahvrpntMazurPrimeSupportReceiver27_of_cofinalPrimePredecessors
    (hCofinal : EligibleBadBasinHasCofinalPrimePredecessors27) :
    AHVRPNTMazurPrimeSupportReceiver27 :=
  ahvrpntMazurPrimeSupportReceiver27_of_primePredecessorSupport
    (eligibleBadBasinHasPrimePredecessor27_of_cofinal hCofinal)

/-- The concrete prime-predecessor support target and the generated all-cutoff
finite-check family imply full Collatz. -/
theorem COLLATZ_OF_PRIME_PREDECESSOR_SUPPORT_AND_GENERATED_BATCH_FAMILY_27
    (hSupport : EligibleBadBasinHasPrimePredecessor27)
    (hGenerated : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    CollatzConjecture :=
  collatzConjecture_of_ahvrpntMazurReceiver_generatedBatchFamily27
    (ahvrpntMazurPrimeSupportReceiver27_of_primePredecessorSupport hSupport)
    hGenerated

/-- Cofinal prime-predecessor support plus cofinal generated finite checks imply
full Collatz. -/
theorem COLLATZ_OF_COFINAL_PRIME_PREDECESSORS_AND_COFINAL_GENERATED_CHECKS_27
    (hPrimePred : EligibleBadBasinHasCofinalPrimePredecessors27)
    (hChecks : CofinalGeneratedPrimeBatchChecks27) :
    CollatzConjecture := by
  apply COLLATZ_OF_PRIME_PREDECESSOR_SUPPORT_AND_GENERATED_BATCH_FAMILY_27
    (eligibleBadBasinHasPrimePredecessor27_of_cofinal hPrimePred)
  exact generatedPrimeBatchFamily27_of_cofinalChecks hChecks

end AttackOnCollatz
