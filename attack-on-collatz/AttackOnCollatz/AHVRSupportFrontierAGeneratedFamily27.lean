import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27
import AttackOnCollatz.AHVRSupportFrontierAPrimeSupportEquivalence27

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-!
# Exact generated-batch characterization of prime support

The reusable generator always proposes the smaller prime `2`.  This module
proves that a sufficiently large uniform fuel exists at every finite cutoff
exactly when every prime shortcut orbit reaches `1`.  The Boolean batch checker
remains authoritative at every cutoff.
-/

/-- The bounded search returns a genuine hit on `2` whenever one occurs within
its supplied fuel. -/
theorem frontierAStepsToTwoFuel27_correct :
    ∀ fuel n : ℕ,
      (∃ t : ℕ, t ≤ fuel ∧ iterate t n = 2) →
      iterate (frontierAStepsToTwoFuel27 fuel n) n = 2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro n h
      rcases h with ⟨t, ht, hhit⟩
      have ht0 : t = 0 := by omega
      subst t
      simpa [frontierAStepsToTwoFuel27, iterate] using hhit
  | succ fuel ih =>
      intro n h
      by_cases hn : n = 2
      · subst n
        simp [frontierAStepsToTwoFuel27, iterate]
      · rcases h with ⟨t, ht, hhit⟩
        cases t with
        | zero =>
            have : n = 2 := by simpa [iterate] using hhit
            exact False.elim (hn this)
        | succ t =>
            have htLe : t ≤ fuel := by omega
            have htail : iterate t (step n) = 2 := by
              simpa [iterate] using hhit
            have hrec := ih (step n) ⟨t, htLe, htail⟩
            simp only [frontierAStepsToTwoFuel27, hn, if_false]
            change iterate (frontierAStepsToTwoFuel27 fuel (step n))
              (step n) = 2
            exact hrec

/-- At each finite cutoff, prime-start Collatz supplies one finite uniform fuel
for which the generated `q = 2` batch passes the exact Boolean checker. -/
theorem exists_frontierAGeneratedPrimeCoalescenceBatchFuel27
    (hPrime : FrontierAPrimeSupportCollatz27) (X : ℕ) :
    ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true := by
  classical
  let inputs := frontierAPrimeCoalescenceInputs27 X
  have hHit : ∀ i : ↥inputs, ∃ t : ℕ, iterate t i.1 = 2 := by
    intro i
    have hiMem : i.1 ∈ frontierAPrimeCoalescenceInputs27 X := by
      simpa [inputs] using i.2
    have hiPrime : Nat.Prime i.1 := by
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hiMem).1).2
    obtain ⟨r, hr⟩ := hPrime i.1 hiPrime
    refine ⟨r + 1, ?_⟩
    rw [iterate_add_constructive27, hr]
    norm_num [iterate, step]
  let hitTime : ↥inputs → ℕ := fun i => Classical.choose (hHit i)
  let fuel : ℕ := (Finset.univ : Finset ↥inputs).sup hitTime
  refine ⟨fuel, ?_⟩
  apply (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    (frontierAGeneratedPrimeCoalescenceBatch27 X fuel)).2
  intro i
  have hiMem : i.1 ∈ frontierAPrimeCoalescenceInputs27 X := i.2
  have hiGt : 2 < i.1 := (Finset.mem_filter.mp hiMem).2
  have hle : hitTime i ≤ fuel := by
    exact Finset.le_sup (f := hitTime) (Finset.mem_univ i)
  have hhitTime : iterate (hitTime i) i.1 = 2 := by
    exact Classical.choose_spec (hHit i)
  have hcorrect :
      iterate (frontierAStepsToTwoFuel27 fuel i.1) i.1 = 2 :=
    frontierAStepsToTwoFuel27_correct fuel i.1
      ⟨hitTime i, hle, hhitTime⟩
  change Nat.Prime 2 ∧ 2 < i.1 ∧
    iterate (frontierAStepsToTwoFuel27 fuel i.1) i.1 = iterate 0 2
  exact ⟨Nat.prime_two, hiGt, by simpa [iterate] using hcorrect⟩

/-- A generated Boolean-accepted batch exists at every finite prime cutoff. -/
def FrontierAGeneratedPrimeCoalescenceBatchFamily27 : Prop :=
  ∀ X : ℕ, ∃ fuel : ℕ,
    (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true

/-- Prime-start Collatz produces the generated family. -/
theorem frontierAGeneratedPrimeCoalescenceBatchFamily27_of_primeSupport
    (hPrime : FrontierAPrimeSupportCollatz27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 := by
  intro X
  exact exists_frontierAGeneratedPrimeCoalescenceBatchFuel27 hPrime X

/-- The generated family is already an accepted arbitrary batch family, hence
recovers prime-start Collatz through the existing exact equivalence. -/
theorem frontierAPrimeSupportCollatz27_of_generatedBatchFamily
    (hGenerated : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    FrontierAPrimeSupportCollatz27 := by
  apply Iff.mpr FRONTIER_A_PRIME_SUPPORT_IFF_CHECKED_BATCH_FAMILY
  intro X
  obtain ⟨fuel, hcheck⟩ := hGenerated X
  exact ⟨frontierAGeneratedPrimeCoalescenceBatch27 X fuel, hcheck⟩

/-- Exact global characterization by the fixed-`2` generated finite checker. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY :
    FrontierAPrimeSupportCollatz27 ↔
      FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  ⟨frontierAGeneratedPrimeCoalescenceBatchFamily27_of_primeSupport,
    frontierAPrimeSupportCollatz27_of_generatedBatchFamily⟩

/-- Full shortcut Collatz supplies a successful generated batch at every finite
prime cutoff. -/
theorem generatedPrimeBatchFamily27_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 := by
  apply frontierAGeneratedPrimeCoalescenceBatchFamily27_of_primeSupport
  intro p hp
  exact hCollatz p hp.pos

end AttackOnCollatz
