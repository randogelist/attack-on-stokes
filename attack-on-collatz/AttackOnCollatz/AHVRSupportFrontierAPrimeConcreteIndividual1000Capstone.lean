import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual100Capstone
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual200
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual300
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual400
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual500
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual600
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual700
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual800
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual900
import AttackOnCollatz.AHVRSupportFrontierAPrimeConcreteIndividual1000

set_option autoImplicit false

namespace AttackOnCollatz

/-- Public prime certification through `1000`, assembled from independently
checked concrete-prime ranges. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_INDIVIDUALLY_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p := by
  intro p hp hpLe
  by_cases h100 : p ≤ 100
  · exact FRONTIER_A_PRIME_CUTOFF_100_INDIVIDUALLY_CERTIFIED p hp h100
  by_cases h200 : p ≤ 200
  · exact frontierA_primes_101_200_individually_certified hp (by omega) h200
  by_cases h300 : p ≤ 300
  · exact frontierA_primes_201_300_individually_certified hp (by omega) h300
  by_cases h400 : p ≤ 400
  · exact frontierA_primes_301_400_individually_certified hp (by omega) h400
  by_cases h500 : p ≤ 500
  · exact frontierA_primes_401_500_individually_certified hp (by omega) h500
  by_cases h600 : p ≤ 600
  · exact frontierA_primes_501_600_individually_certified hp (by omega) h600
  by_cases h700 : p ≤ 700
  · exact frontierA_primes_601_700_individually_certified hp (by omega) h700
  by_cases h800 : p ≤ 800
  · exact frontierA_primes_701_800_individually_certified hp (by omega) h800
  by_cases h900 : p ≤ 900
  · exact frontierA_primes_801_900_individually_certified hp (by omega) h900
  · exact frontierA_primes_901_1000_individually_certified hp (by omega) hpLe

end AttackOnCollatz
