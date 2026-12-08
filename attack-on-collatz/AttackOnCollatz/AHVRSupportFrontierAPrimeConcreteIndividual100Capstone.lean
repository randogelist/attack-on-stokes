import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual25
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual50
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual75
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual100

set_option autoImplicit false

namespace AttackOnCollatz

/-- Public prime certification through `100`, assembled from four independent
proof-producing concrete-prime ranges. -/
theorem FRONTIER_A_PRIME_CUTOFF_100_INDIVIDUALLY_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 100 → ReachesOne p := by
  intro p hp hpLe
  by_cases h25 : p ≤ 25
  · exact FRONTIER_A_PRIME_CUTOFF_25_INDIVIDUALLY_CERTIFIED p hp h25
  by_cases h50 : p ≤ 50
  · exact frontierA_primes_26_50_individually_certified hp (by omega) h50
  by_cases h75 : p ≤ 75
  · exact frontierA_primes_51_75_individually_certified hp (by omega) h75
  · exact frontierA_primes_76_100_individually_certified hp (by omega) hpLe

end AttackOnCollatz
