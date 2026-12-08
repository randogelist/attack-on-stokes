import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced generated checker on primes in `[51,75]`. -/
theorem frontierAPrimeInterval051_075_check :
    frontierAGeneratedPrimeIntervalCheck27 51 75 200 = true := by
  decide

end AttackOnCollatz
