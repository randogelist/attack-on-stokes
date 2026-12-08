import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked25To1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced checks for chunk indices `20,...,29`. -/
theorem frontierAPrimeChunk25GroupC_check
    (j : ℕ) (hlo : 20 ≤ j) (hhi : j < 30) :
    frontierAPrimeChunk25Check j = true := by
  interval_cases j <;> decide

end AttackOnCollatz
