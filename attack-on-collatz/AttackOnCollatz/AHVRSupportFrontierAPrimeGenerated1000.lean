import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificate27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Generated executable prime-coalescence batch through 1000

The bounded recursive search returns the first shortcut-iteration count at
which the current value is `2`, provided that this happens within the supplied
fuel.  Failure to hit `2` does not receive a special success value: the final
Boolean batch checker still verifies the exact iterate equation for every prime
input.  Thus an insufficient fuel bound makes the theorem fail rather than
silently admitting a certificate.
-/

/-- Bounded search count for a hit on `2`. -/
def frontierAStepsToTwoFuel27 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 2 then 0 else frontierAStepsToTwoFuel27 fuel (step n) + 1

/-- Uniform generated raw batch: every prime is proposed to coalesce with `2`. -/
def frontierAGeneratedPrimeCoalescenceBatch1000 :
    FrontierARawPrimeCoalescenceBatch27 1000 where
  certificate := fun i =>
    { q := 2
      leftSteps := frontierAStepsToTwoFuel27 1000 i.1
      rightSteps := 0 }

/-- All primes `2 < p ≤ 1000` pass the exact finite coalescence checker. -/
theorem frontierAGeneratedPrimeCoalescenceBatch1000_check :
    frontierAGeneratedPrimeCoalescenceBatch1000.check = true := by
  native_decide

/-- Logical validity extracted from the evaluated cutoff-1000 checker. -/
theorem frontierAGeneratedPrimeCoalescenceBatch1000_valid :
    frontierAGeneratedPrimeCoalescenceBatch1000.Valid :=
  FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff.mp
    frontierAGeneratedPrimeCoalescenceBatch1000_check

end AttackOnCollatz
