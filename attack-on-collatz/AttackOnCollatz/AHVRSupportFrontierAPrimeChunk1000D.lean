import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[801,900]`. -/
theorem frontierAPrimeChunk801_900_check :
    frontierAGeneratedPrimeIntervalCheck27 801 900
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[901,1000]`. -/
theorem frontierAPrimeChunk901_1000_check :
    frontierAGeneratedPrimeIntervalCheck27 901 1000
      frontierAPrimeChunkFuel1000 = true := by
  decide

end AttackOnCollatz
