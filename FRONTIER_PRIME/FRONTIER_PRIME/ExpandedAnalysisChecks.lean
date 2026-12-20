import FRONTIER_PRIME.ExpandedAnalysis
open FrontierPrime.Expanded

example : E10_Family → E12_UniformPsi := E12_of_E10
example (h : E09_Family) : E02_DepthStatement ∧ E03_HitStatement ∧
    (CX_DedekindGRH → E15_RealTailStatement) := FRONTIER_PRIME_FINAL_OF_E09 h

#print axioms FrontierPrime.Expanded.E10_of_E09
#print axioms FrontierPrime.Expanded.E11_of_E10
#print axioms FrontierPrime.Expanded.E12_of_E10
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09
