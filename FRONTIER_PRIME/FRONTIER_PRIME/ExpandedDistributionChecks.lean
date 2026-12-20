import FRONTIER_PRIME.ExpandedDistribution

open FrontierPrime.Expanded

example : E13_UniformChebotarev → E14_DistributionGoal := E14_of_E13
example : E14_DistributionGoal → E16_RequestedStatements := E16_of_distribution
example (h : E13_UniformChebotarev) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) := final_of_chebotarev h

#print axioms FrontierPrime.Expanded.E14_of_E13
#print axioms FrontierPrime.Expanded.E15_of_distribution
#print axioms FrontierPrime.Expanded.E16_of_distribution
#print axioms FrontierPrime.Expanded.final_of_chebotarev
