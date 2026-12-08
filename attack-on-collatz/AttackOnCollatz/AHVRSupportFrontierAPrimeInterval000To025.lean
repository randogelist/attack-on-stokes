import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[0,25]`. -/
theorem frontierAPrimeInterval000_025_check :
    frontierAGeneratedPrimeIntervalCheck27 0 25 200 = true := by
  decide

end AttackOnCollatz
