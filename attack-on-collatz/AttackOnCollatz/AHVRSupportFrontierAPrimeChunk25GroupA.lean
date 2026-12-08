import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked25To1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced checks for chunk indices `0,...,9`. -/
theorem frontierAPrimeChunk25GroupA_check
    (j : ℕ) (hj : j < 10) : frontierAPrimeChunk25Check j = true := by
  interval_cases j <;> decide

end AttackOnCollatz
