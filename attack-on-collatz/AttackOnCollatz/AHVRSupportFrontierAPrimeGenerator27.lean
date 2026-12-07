import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificate27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Reusable bounded prime-coalescence generator

The generator proposes the fixed smaller prime `2` and searches for a bounded
shortcut time at which each input reaches it. The independent Boolean batch
checker remains authoritative: exhausted fuel produces no success flag and an
incorrect generated time makes the cutoff theorem fail.
-/

/-- Bounded recursive search count for a hit on `2`. -/
def frontierAStepsToTwoFuel27 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 2 then 0 else frontierAStepsToTwoFuel27 fuel (step n) + 1

/-- Generated raw batch at cutoff `X` with uniform search fuel. -/
def frontierAGeneratedPrimeCoalescenceBatch27 (X fuel : ℕ) :
    FrontierARawPrimeCoalescenceBatch27 X where
  certificate := fun i =>
    { q := 2
      leftSteps := frontierAStepsToTwoFuel27 fuel i.1
      rightSteps := 0 }

end AttackOnCollatz
