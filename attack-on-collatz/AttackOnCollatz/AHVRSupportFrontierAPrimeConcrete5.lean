import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificateTransfer27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Concrete executable prime-coalescence batch through 5

The only prime inputs strictly above two at cutoff five are `3` and `5`.
Their shortcut trajectories meet the prime `2` after four and three steps,
respectively. Unlike the conditional all-cutoff family, this batch is explicit
finite data and its Boolean checker is reduced by the Lean kernel.
-/

/-- Explicit raw certificates for every prime `2 < p ≤ 5`. -/
def frontierAPrimeCoalescenceBatch5 :
    FrontierARawPrimeCoalescenceBatch27 5 where
  certificate := fun i =>
    if i.1 = 3 then
      { q := 2
        leftSteps := 4
        rightSteps := 0 }
    else
      { q := 2
        leftSteps := 3
        rightSteps := 0 }

/-- The concrete cutoff-five batch passes the executable Boolean checker. -/
theorem frontierAPrimeCoalescenceBatch5_check :
    frontierAPrimeCoalescenceBatch5.check = true := by
  decide

/-- Logical validity extracted from the successful executable check. -/
theorem frontierAPrimeCoalescenceBatch5_valid :
    frontierAPrimeCoalescenceBatch5.Valid :=
  (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff
    frontierAPrimeCoalescenceBatch5).1
      frontierAPrimeCoalescenceBatch5_check

/-- Every prime at most five reaches one; for primes above two this is extracted
from the accepted concrete batch rather than reproved by separate trajectories. -/
theorem frontierA_all_primes_le_5_reach_one
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 5) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    have hmem : p ∈ frontierAPrimeCoalescenceInputs27 5 := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hpLe⟩, hp⟩
      · exact hpgt
    let i : ↥(frontierAPrimeCoalescenceInputs27 5) := ⟨p, hmem⟩
    have hValid := frontierAPrimeCoalescenceBatch5_valid i
    apply reachesOne_of_validPrimeCoalescenceCert27_to_two hValid
    · simp [frontierAPrimeCoalescenceBatch5]
    · simp [frontierAPrimeCoalescenceBatch5]

/-- Public finite certification endpoint.  Its scope is exactly the prime
inputs `p ≤ 5`; it is not the global Collatz statement. -/
theorem FRONTIER_A_PRIME_CUTOFF_5_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 5 → ReachesOne p := by
  intro p hp hpLe
  exact frontierA_all_primes_le_5_reach_one hp hpLe

end AttackOnCollatz
