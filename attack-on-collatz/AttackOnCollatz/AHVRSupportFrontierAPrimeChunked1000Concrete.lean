import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk1000A
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk1000B
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk1000C
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk1000D

set_option autoImplicit false

namespace AttackOnCollatz

/-- Concrete ten-block witness through cutoff 1000. -/
def frontierAPrimeChunked1000ConcreteWitness27 :
    FrontierAPrimeChunked1000Witness27 where
  block000_100 := frontierAPrimeChunk000_100_check
  block101_200 := frontierAPrimeChunk101_200_check
  block201_300 := frontierAPrimeChunk201_300_check
  block301_400 := frontierAPrimeChunk301_400_check
  block401_500 := frontierAPrimeChunk401_500_check
  block501_600 := frontierAPrimeChunk501_600_check
  block601_700 := frontierAPrimeChunk601_700_check
  block701_800 := frontierAPrimeChunk701_800_check
  block801_900 := frontierAPrimeChunk801_900_check
  block901_1000 := frontierAPrimeChunk901_1000_check

/-- Public kernel-checked prime certification through 1000, assembled from ten
independent interval checks. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_CHUNKED_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p :=
  FRONTIER_A_PRIME_CUTOFF_1000_OF_CHUNKED_WITNESS
    frontierAPrimeChunked1000ConcreteWitness27

end AttackOnCollatz
