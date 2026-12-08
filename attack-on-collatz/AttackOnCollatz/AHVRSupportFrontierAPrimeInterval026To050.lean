import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[26,50]`. -/
theorem frontierAPrimeInterval026_050_check :
    frontierAGeneratedPrimeIntervalCheck27 26 50 200 = true := by
  decide

end AttackOnCollatz
