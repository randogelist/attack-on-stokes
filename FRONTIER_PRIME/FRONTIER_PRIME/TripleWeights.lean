import FRONTIER_PRIME.Depth
import FRONTIER_PRIME.TripleWeights.Construction

/-! No splitting-field input is imported on this path. The original implications
in Depth remain available separately for clients using other sieve plans. -/

namespace FrontierPrime
open PrimeSeedAdmissibility

theorem FRONTIER_PRIME_TRIPLE_WEIGHTS : TripleWeights := TW.construct

theorem FRONTIER_PRIME_DEPTH_TAIL_UNCONDITIONAL : TailBound deepMass 2 :=
  depth_tail_of_weights FRONTIER_PRIME_TRIPLE_WEIGHTS

/-- All prime roots and all depths starting at two. -/
theorem FRONTIER_PRIME_DEPTH_UNCONDITIONAL : DepthStatement :=
  FRONTIER_PRIME_DEPTH FRONTIER_PRIME_TRIPLE_WEIGHTS

theorem FRONTIER_PRIME_NESTED_UNCONDITIONAL :
    (∀ r : PrimeRoot, Summable (fun n : ℕ => mass (node (r,n)))) ∧
    Summable (fun r : PrimeRoot => ∑' n : ℕ, mass (node (r,n))) ∧
    (∑' z : PrimeRoot × ℕ, mass (node z)) =
      ∑' r : PrimeRoot, ∑' n : ℕ, mass (node (r,n)) :=
  FRONTIER_PRIME_NESTED FRONTIER_PRIME_TRIPLE_WEIGHTS

/-- The subseries selects actual Mersenne primes at the given exponents. -/
theorem FRONTIER_PRIME_HITS_UNCONDITIONAL :
    Summable (fun z : {z : PrimeRoot × ℕ // Nat.Prime (mersenne (node z))} =>
      mass (node z.val)) :=
  FRONTIER_PRIME_HITS FRONTIER_PRIME_TRIPLE_WEIGHTS

end FrontierPrime
