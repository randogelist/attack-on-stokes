import FRONTIER_PRIME.main
import FRONTIER_PRIME.TripleWeightsChecks

/-! Work checks for the assigned native worker. The target types are written
out again to expose the depth convention, strict cutoff and the CX boundary. -/
open FrontierPrime PrimeSeedAdmissibility Filter Asymptotics
open scoped Classical

example (h : TripleWeights) :
    Summable (fun z : PrimeRoot × ℕ =>
      Real.log (primeChain z.1.val (z.2+2) : ℝ) / (primeChain z.1.val (z.2+2) : ℝ)) :=
  FRONTIER_PRIME_DEPTH h

example (h : SplitWeights) (hC : EffectiveSplitting)
    (hGRH : TheEndOfRH.ALL_FIELD_DEDEKIND_RH) :
    Summable (fun r : ℕ => if exceptional r then 1 / (r : ℝ) else 0) ∧
    (fun x : ℝ => ∑' r : ℕ,
      if x < (r : ℝ) ∧ exceptional r then 1 / (r : ℝ) else 0)
      =O[atTop] (fun x : ℝ => Real.log (Real.log x) / Real.log x) :=
  FRONTIER_PRIME_CX h hC hGRH

#check FrontierPrime.FRONTIER_PRIME_NESTED
#check FrontierPrime.FRONTIER_PRIME_HITS
#check FrontierPrime.FRONTIER_PRIME_OF_DIAGONALS
#check FrontierPrime.FRONTIER_PRIME
#print axioms FrontierPrime.FRONTIER_PRIME_DEPTH
#print axioms FrontierPrime.FRONTIER_PRIME_CX
#print axioms FrontierPrime.FRONTIER_PRIME
