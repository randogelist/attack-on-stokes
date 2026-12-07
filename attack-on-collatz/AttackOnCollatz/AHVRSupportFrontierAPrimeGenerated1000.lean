import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Generated executable prime-coalescence batch through 1000

The reusable bounded generator proposes coalescence with `2`. Failure to hit
`2` within the supplied fuel does not receive a special success value: the
independent Boolean checker still verifies the exact iterate equation for every
prime input.
-/

/-- Uniform generated raw batch through 1000 with 1000 search steps. -/
def frontierAGeneratedPrimeCoalescenceBatch1000 :
    FrontierARawPrimeCoalescenceBatch27 1000 :=
  frontierAGeneratedPrimeCoalescenceBatch27 1000 1000

/-- All primes `2 < p ≤ 1000` pass the exact finite coalescence checker.
The decision proof is reduced by the kernel; no native evaluator is trusted. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frontierAGeneratedPrimeCoalescenceBatch1000_check :
    frontierAGeneratedPrimeCoalescenceBatch1000.check = true := by
  decide

/-- Logical validity extracted from the evaluated cutoff-1000 checker. -/
theorem frontierAGeneratedPrimeCoalescenceBatch1000_valid :
    frontierAGeneratedPrimeCoalescenceBatch1000.Valid :=
  (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    frontierAGeneratedPrimeCoalescenceBatch1000).1
      frontierAGeneratedPrimeCoalescenceBatch1000_check

/-- Every prime strictly above two and at most 1000 reaches `2` at the
checker-supplied bounded-search time. -/
theorem frontierAPrime_le_1000_reaches_two
    {p : ℕ} (hp : Nat.Prime p) (hpgt : 2 < p) (hpLe : p ≤ 1000) :
    ∃ t : ℕ, iterate t p = 2 := by
  have hmem : p ∈ frontierAPrimeCoalescenceInputs27 1000 := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hpLe⟩, hp⟩
    · exact hpgt
  let i : ↥(frontierAPrimeCoalescenceInputs27 1000) := ⟨p, hmem⟩
  have hValid := frontierAGeneratedPrimeCoalescenceBatch1000_valid i
  refine ⟨frontierAStepsToTwoFuel27 1000 p, ?_⟩
  simpa [frontierAGeneratedPrimeCoalescenceBatch1000,
    frontierAGeneratedPrimeCoalescenceBatch27, i, iterate] using hValid.2.2

/-- Every prime strictly above two and at most 1000 reaches `1`. -/
theorem frontierAPrime_le_1000_reaches_one
    {p : ℕ} (hp : Nat.Prime p) (hpgt : 2 < p) (hpLe : p ≤ 1000) :
    ReachesOne p := by
  obtain ⟨t, ht⟩ := frontierAPrime_le_1000_reaches_two hp hpgt hpLe
  refine ⟨t + 1, ?_⟩
  rw [iterate_add_constructive27, ht]
  norm_num [iterate, step]

/-- Every prime at most 1000, including the base prime `2`, reaches `1`. -/
theorem frontierA_all_primes_le_1000_reach_one
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 1000) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    exact frontierAPrime_le_1000_reaches_one hp hpgt hpLe

/-- Public finite certification endpoint through prime cutoff 1000. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p := by
  intro p hp hpLe
  exact frontierA_all_primes_le_1000_reach_one hp hpLe

end AttackOnCollatz
