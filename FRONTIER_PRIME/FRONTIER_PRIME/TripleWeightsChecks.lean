import FRONTIER_PRIME.TripleWeights

/-! Dedicated work target for the three-form construction and its corollaries. -/
open FrontierPrime PrimeSeedAdmissibility

example : TripleWeights := FRONTIER_PRIME_TRIPLE_WEIGHTS

example : Summable (fun z : PrimeRoot × ℕ =>
    Real.log (primeChain z.1.val (z.2+2) : ℝ) / (primeChain z.1.val (z.2+2) : ℝ)) :=
  FRONTIER_PRIME_DEPTH_UNCONDITIONAL

example : Summable (fun z : {z : PrimeRoot × ℕ //
    Nat.Prime (mersenne (primeChain z.1.val (z.2+2)))} =>
    Real.log (primeChain z.val.1.val (z.val.2+2) : ℝ) /
      (primeChain z.val.1.val (z.val.2+2) : ℝ)) :=
  FRONTIER_PRIME_HITS_UNCONDITIONAL

#check FrontierPrime.TW.plan_form
#check FrontierPrime.TW.mass_bound
#check FrontierPrime.TW.error_le
#print axioms FrontierPrime.FRONTIER_PRIME_TRIPLE_WEIGHTS
#print axioms FrontierPrime.FRONTIER_PRIME_DEPTH_TAIL_UNCONDITIONAL
#print axioms FrontierPrime.FRONTIER_PRIME_DEPTH_UNCONDITIONAL
#print axioms FrontierPrime.FRONTIER_PRIME_NESTED_UNCONDITIONAL
#print axioms FrontierPrime.FRONTIER_PRIME_HITS_UNCONDITIONAL
