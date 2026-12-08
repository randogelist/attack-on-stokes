import AttackOnCollatz.AHVRSupportFrontierAExecutablePackage27
import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerated1000

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Concrete cutoff-1000 admission adjunct

This module is intentionally separate from the conditional global closure
package.  It records only the independently evaluated finite batch and the
finite prime-reachability theorem obtained from that batch.
-/

/-- Concrete accepted finite batch through cutoff 1000. -/
theorem NONEMPTY_CHECKED_FRONTIER_A_PRIME_BATCH_1000 :
    ∃ batch : FrontierARawPrimeCoalescenceBatch27 1000,
      batch.check = true :=
  ⟨frontierAGeneratedPrimeCoalescenceBatch1000,
    frontierAGeneratedPrimeCoalescenceBatch1000_check⟩

/-- Finite prime-support conclusion carried by the concrete batch. -/
theorem FRONTIER_A_ALL_PRIMES_LE_1000_REACH_ONE :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p := by
  intro p hp hpLe
  exact frontierA_all_primes_le_1000_reach_one hp hpLe

end AttackOnCollatz
