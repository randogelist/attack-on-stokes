import FRONTIER_PRIME.Spine.DepthSeries

/-! The depth theorem is isolated from all number-field hypotheses. -/
namespace FrontierPrime

/-- All roots, every depth starting at two. The pending input is the
uniform finite three-form sieve construction. -/
theorem FRONTIER_PRIME_DEPTH (weights : TripleWeights) : DepthStatement :=
  depth_series_of_tail (depth_tail_of_weights weights)

open PrimeSeedAdmissibility

/-- Literal iterated sums. Each inner series converges and so does their sum
over roots. The second index is shifted by two exactly once in node. -/
theorem FRONTIER_PRIME_NESTED (weights : TripleWeights) :
    (∀ r : PrimeRoot, Summable (fun n : ℕ => mass (node (r,n)))) ∧
    Summable (fun r : PrimeRoot => ∑' n : ℕ, mass (node (r,n))) ∧
    (∑' z : PrimeRoot × ℕ, mass (node z)) =
      ∑' r : PrimeRoot, ∑' n : ℕ, mass (node (r,n)) := by
  have hs : Summable (fun z : PrimeRoot × ℕ => mass (node z)) :=
    FRONTIER_PRIME_DEPTH weights
  exact ⟨hs.prod_factor, hs.prod, hs.tsum_prod⟩

/-- The subseries of genuine Mersenne-prime exponents, with no upper cutoff. -/
theorem FRONTIER_PRIME_HITS (weights : TripleWeights) :
    Summable (fun z : {z : PrimeRoot × ℕ // Nat.Prime (mersenne (node z))} =>
      mass (node z.val)) := by
  have hs : Summable (fun z : PrimeRoot × ℕ => mass (node z)) :=
    FRONTIER_PRIME_DEPTH weights
  exact hs.subtype {z : PrimeRoot × ℕ | Nat.Prime (mersenne (node z))}

end FrontierPrime
