import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27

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
  FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff.mp
    frontierAGeneratedPrimeCoalescenceBatch100_check

end AttackOnCollatz
