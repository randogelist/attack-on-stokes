import FRONTIER_PRIME.ExpandedGrowthChecks
import FRONTIER_PRIME.ExpandedArithmeticChecks
import FRONTIER_PRIME.ExpandedAnalysisChecks
import FRONTIER_PRIME.ExpandedReductionChecks
import FRONTIER_PRIME.ExpandedZerosChecks
import FRONTIER_PRIME.ExpandedConstruction

open FrontierPrime.Expanded

example (h : E09_Family) : E16_RequestedStatements := E16_of_E09 h
example (h : E09_Family) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E09 h

#print axioms FrontierPrime.Expanded.E01_through_E08
#print axioms FrontierPrime.Expanded.E09_family_of_one
#print axioms FrontierPrime.Expanded.E12_of_E09
#print axioms FrontierPrime.Expanded.E16_of_E09
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09
#print axioms FrontierPrime.Expanded.E09_of_completion_data
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_COMPLETIONS
