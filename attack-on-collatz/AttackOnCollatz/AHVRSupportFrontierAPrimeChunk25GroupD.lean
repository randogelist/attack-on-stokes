import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked25To1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced checks for chunk indices `30,...,39`. -/
theorem frontierAPrimeChunk25GroupD_check
    (j : ℕ) (hlo : 30 ≤ j) (hhi : j < 40) :
    frontierAPrimeChunk25Check j = true := by
  interval_cases j <;> decide

end AttackOnCollatz
