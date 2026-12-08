import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[601,700]`. -/
theorem frontierAPrimeChunk601_700_check :
    frontierAGeneratedPrimeIntervalCheck27 601 700
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[701,800]`. -/
theorem frontierAPrimeChunk701_800_check :
    frontierAGeneratedPrimeIntervalCheck27 701 800
      frontierAPrimeChunkFuel1000 = true := by
  decide

end AttackOnCollatz
