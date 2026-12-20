import FRONTIER_PRIME.ExpandedGrowthChecks
import FRONTIER_PRIME.ExpandedDivisionChecks
import FRONTIER_PRIME.ExpandedCircleChecks
import FRONTIER_PRIME.Euler.DyadicHadamard
import FRONTIER_PRIME.Euler.RealZetaBound
import FRONTIER_PRIME.Euler.RealAgreement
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

#print axioms FrontierPrime.Expanded.real_zeta_bound
#print axioms FrontierPrime.Expanded.completion_of_real_agreement
#print axioms FrontierPrime.Expanded.genus_log_subquadratic
#print axioms FrontierPrime.Expanded.dyadic_hadamard
#print axioms FrontierPrime.Expanded.E09_of_entire_growth
#print axioms FrontierPrime.Expanded.E01_through_E08
#print axioms FrontierPrime.Expanded.E09_family_of_one
#print axioms FrontierPrime.Expanded.E12_of_E09
#print axioms FrontierPrime.Expanded.E16_of_E09
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09
#print axioms FrontierPrime.Expanded.E09_of_completion_data
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_COMPLETIONS
