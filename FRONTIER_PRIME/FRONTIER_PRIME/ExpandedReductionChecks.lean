import FRONTIER_PRIME.ExpandedReduction

open FrontierPrime.Expanded

example : E12_UniformPsi → E13_UniformChebotarev := E13_of_E12
example : E12_PrimePowerGoal → E14_DistributionGoal := E14_of_prime_power_goal
example (h : E12_PrimePowerGoal) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_PRIME_POWER_GOAL h

#print axioms FrontierPrime.Expanded.E13_of_E12
#print axioms FrontierPrime.Expanded.E14_of_prime_power_goal
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_PRIME_POWER_GOAL
