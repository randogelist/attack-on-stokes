import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27
import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificateTransfer27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Intermediate generated prime batch through 100

This smaller kernel-reduced admission validates the reusable generator before
the cutoff-1000 target is attempted. The uniform fuel 500 is deliberately much
larger than the finite trajectories being checked; correctness is still decided
only by the independent exact batch checker.
-/

def frontierAGeneratedPrimeCoalescenceBatch100 :
    FrontierARawPrimeCoalescenceBatch27 100 :=
  frontierAGeneratedPrimeCoalescenceBatch27 100 500

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frontierAGeneratedPrimeCoalescenceBatch100_check :
    frontierAGeneratedPrimeCoalescenceBatch100.check = true := by
  decide

theorem frontierAGeneratedPrimeCoalescenceBatch100_valid :
    frontierAGeneratedPrimeCoalescenceBatch100.Valid :=
  (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    frontierAGeneratedPrimeCoalescenceBatch100).1
      frontierAGeneratedPrimeCoalescenceBatch100_check

/-- Every prime at most 100 reaches one, with all non-base cases extracted from
the accepted generated batch. -/
theorem frontierA_all_primes_le_100_reach_one
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 100) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    have hmem : p ∈ frontierAPrimeCoalescenceInputs27 100 := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hpLe⟩, hp⟩
      · exact hpgt
    let i : ↥(frontierAPrimeCoalescenceInputs27 100) := ⟨p, hmem⟩
    have hValid := frontierAGeneratedPrimeCoalescenceBatch100_valid i
    apply reachesOne_of_validPrimeCoalescenceCert27_to_two hValid
    · simp [frontierAGeneratedPrimeCoalescenceBatch100,
        frontierAGeneratedPrimeCoalescenceBatch27]
    · simp [frontierAGeneratedPrimeCoalescenceBatch100,
        frontierAGeneratedPrimeCoalescenceBatch27]

/-- Public finite certification endpoint through prime cutoff 100. -/
theorem FRONTIER_A_PRIME_CUTOFF_100_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 100 → ReachesOne p := by
  intro p hp hpLe
  exact frontierA_all_primes_le_100_reach_one hp hpLe

end AttackOnCollatz
