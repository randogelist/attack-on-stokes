import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Diagnostic-only witness data exporter

This module is not proof evidence. It prints candidate bounded-search times for
prime starts through 1000 so that explicit certificate data can be prepared if
kernel reduction of the search function remains too expensive. Every exported
candidate must still be checked by an independent Lean theorem before use.
-/

def frontierAPrimesThrough1000 : List ℕ :=
  (List.range 1001).filter fun p => decide (Nat.Prime p ∧ 2 < p)

def frontierAPrimeWitnessData1000 : List (ℕ × ℕ) :=
  frontierAPrimesThrough1000.map fun p =>
    (p, frontierAStepsToTwoFuel27 200 p)

#eval frontierAPrimeWitnessData1000

end AttackOnCollatz
