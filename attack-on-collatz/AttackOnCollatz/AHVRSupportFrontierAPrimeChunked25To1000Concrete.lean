import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk25GroupA
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk25GroupB
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk25GroupC
import AttackOnCollatz.AHVRSupportFrontierAPrimeChunk25GroupD

set_option autoImplicit false

namespace AttackOnCollatz

/-- Concrete checked family of all forty 25-wide chunks through 1000. -/
def frontierAPrimeChunked25To1000ConcreteWitness27 :
    FrontierAPrimeChunked25To1000Witness27 where
  checked := by
    intro j hj
    by_cases h10 : j < 10
    · exact frontierAPrimeChunk25GroupA_check j h10
    by_cases h20 : j < 20
    · exact frontierAPrimeChunk25GroupB_check j (by omega) h20
    by_cases h30 : j < 30
    · exact frontierAPrimeChunk25GroupC_check j (by omega) h30
    · exact frontierAPrimeChunk25GroupD_check j (by omega) hj

/-- Public kernel-checked certification of every prime through 1000. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_CHUNKED_25_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p :=
  FRONTIER_A_PRIME_CUTOFF_1000_OF_CHUNKED_25_WITNESS
    frontierAPrimeChunked25To1000ConcreteWitness27

end AttackOnCollatz
