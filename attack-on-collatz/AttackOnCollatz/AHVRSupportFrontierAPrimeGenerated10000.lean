import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27
import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificateTransfer27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Generated executable prime-coalescence batch through 10000

The fixed-`2` generator is run with a uniform fuel of 300. The theorem below is
accepted only if the independent Boolean checker kernel-reduces every prime
certificate at this cutoff; the exploratory fuel estimate is not itself used
as proof evidence.
-/

/-- Uniform generated raw batch through 10000. -/
def frontierAGeneratedPrimeCoalescenceBatch10000 :
    FrontierARawPrimeCoalescenceBatch27 10000 :=
  frontierAGeneratedPrimeCoalescenceBatch27 10000 300

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- All primes `2 < p ≤ 10000` pass the exact finite coalescence checker. -/
theorem frontierAGeneratedPrimeCoalescenceBatch10000_check :
    frontierAGeneratedPrimeCoalescenceBatch10000.check = true := by
  decide

/-- Logical validity extracted from the evaluated cutoff-10000 checker. -/
theorem frontierAGeneratedPrimeCoalescenceBatch10000_valid :
    frontierAGeneratedPrimeCoalescenceBatch10000.Valid :=
  (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    frontierAGeneratedPrimeCoalescenceBatch10000).1
      frontierAGeneratedPrimeCoalescenceBatch10000_check

/-- Every prime at most 10000 reaches one. -/
theorem frontierA_all_primes_le_10000_reach_one
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 10000) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    have hmem : p ∈ frontierAPrimeCoalescenceInputs27 10000 := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hpLe⟩, hp⟩
      · exact hpgt
    let i : ↥(frontierAPrimeCoalescenceInputs27 10000) := ⟨p, hmem⟩
    have hValid := frontierAGeneratedPrimeCoalescenceBatch10000_valid i
    apply reachesOne_of_validPrimeCoalescenceCert27_to_two hValid
    · simp [frontierAGeneratedPrimeCoalescenceBatch10000,
        frontierAGeneratedPrimeCoalescenceBatch27]
    · simp [frontierAGeneratedPrimeCoalescenceBatch10000,
        frontierAGeneratedPrimeCoalescenceBatch27]

/-- Public finite certification endpoint through prime cutoff 10000. -/
theorem FRONTIER_A_PRIME_CUTOFF_10000_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 10000 → ReachesOne p := by
  intro p hp hpLe
  exact frontierA_all_primes_le_10000_reach_one hp hpLe

end AttackOnCollatz
