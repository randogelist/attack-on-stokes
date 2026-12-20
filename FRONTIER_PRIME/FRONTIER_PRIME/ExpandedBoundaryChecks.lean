import FRONTIER_PRIME.ExpandedBoundary

open FrontierPrime.Expanded TheEndOfRH
example (K : Type) [Field K] [NumberField K] (F : DedekindContinuation K)
    (z : ℂ) (hz : 1 ≤ z.re) (hne : z ≠ 1) : F.value z ≠ 0 :=
  continuation_nonzero_ge_one K F hz hne

#print axioms FrontierPrime.Expanded.continuation_nonzero_right
#print axioms FrontierPrime.Expanded.continuation_triple
#print axioms FrontierPrime.Expanded.continuation_nonzero_ge_one
