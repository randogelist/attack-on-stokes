import AttackOnCollatz.AHVRSupportFrontierAClosure27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Minimal prime-coalescence receiver for the FRONTIER_A closure

This module deliberately avoids the legacy AHVR aggregate import tree.  It
states the prime-coalescence endpoint directly in terms of the root shortcut
iterator already used by the structurally merged modulo-27 package.
-/

/-- Every prime above two coalesces with a strictly smaller prime. -/
def FrontierAPrimeCoalescenceDescent27 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧
      ∃ r s : ℕ, iterate r p = iterate s q

/-- Full shortcut Collatz supplies prime coalescence with the fixed smaller
prime `2` at the common state `1`. -/
theorem frontierAPrimeCoalescenceDescent27_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    FrontierAPrimeCoalescenceDescent27 := by
  intro p hp hpgt
  have hpPos : 0 < p := by omega
  obtain ⟨r, hr⟩ := hCollatz p hpPos
  refine ⟨2, Nat.prime_two, hpgt, r, 1, ?_⟩
  rw [hr]
  norm_num [iterate, step]

/-- Structurally merged FRONTIER_A support plus the explicit predecessor-density
premise yields the minimal prime-coalescence endpoint without importing the
unrelated analytic capstone modules. -/
theorem FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_PRIME_COALESCENCE_CORE
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    FrontierAPrimeCoalescenceDescent27 :=
  frontierAPrimeCoalescenceDescent27_of_collatzConjecture
    (FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ W hPred)

end AttackOnCollatz
