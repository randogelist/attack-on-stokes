import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[301,400]`. -/
theorem frontierAPrimeChunk301_400_check :
    frontierAGeneratedPrimeIntervalCheck27 301 400
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[401,500]`. -/
theorem frontierAPrimeChunk401_500_check :
    frontierAGeneratedPrimeIntervalCheck27 401 500
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[501,600]`. -/
theorem frontierAPrimeChunk501_600_check :
    frontierAGeneratedPrimeIntervalCheck27 501 600
      frontierAPrimeChunkFuel1000 = true := by
  decide

end AttackOnCollatz
