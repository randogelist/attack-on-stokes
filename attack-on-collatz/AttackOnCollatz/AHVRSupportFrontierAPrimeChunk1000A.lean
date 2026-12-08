import AttackOnCollatz.AHVRSupportFrontierAPrimeChunked1000

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[0,100]`. -/
theorem frontierAPrimeChunk000_100_check :
    frontierAGeneratedPrimeIntervalCheck27 0 100
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[101,200]`. -/
theorem frontierAPrimeChunk101_200_check :
    frontierAGeneratedPrimeIntervalCheck27 101 200
      frontierAPrimeChunkFuel1000 = true := by
  decide

/-- Kernel-reduced generated checker on primes in `[201,300]`. -/
theorem frontierAPrimeChunk201_300_check :
    frontierAGeneratedPrimeIntervalCheck27 201 300
      frontierAPrimeChunkFuel1000 = true := by
  decide

end AttackOnCollatz
