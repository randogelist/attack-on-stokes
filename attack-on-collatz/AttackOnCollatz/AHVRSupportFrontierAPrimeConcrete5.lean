import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificate27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Concrete executable prime-coalescence batch through 5

The only prime inputs strictly above two at cutoff five are `3` and `5`.
Their shortcut trajectories meet the prime `2` after four and three steps,
respectively.  Unlike the conditional all-cutoff family, this batch is explicit
finite data and its Boolean checker is evaluated by the kernel-facing native
decision procedure.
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
  native_decide

/-- Logical validity extracted from the successful executable check. -/
theorem frontierAPrimeCoalescenceBatch5_valid :
    frontierAPrimeCoalescenceBatch5.Valid :=
  FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff.mp
    frontierAPrimeCoalescenceBatch5_check

end AttackOnCollatz
