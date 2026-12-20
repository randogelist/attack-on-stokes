import FRONTIER_PRIME.ExpandedConstructionChecks
import FRONTIER_PRIME.ExpandedLaplaceChecks
import FRONTIER_PRIME.ExpandedMomentChecks
import FRONTIER_PRIME.ExpandedTheta

open FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] FrontierPrime.Expanded.kFieldNumberField
example {m n : ℕ} (h : ThetaReflection m n) (F : DedekindContinuation (KField m n)) :
    E09_HadamardProduct F := E09_of_theta h F
example (h : ThetaFamily) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_THETA h

#print axioms FrontierPrime.Expanded.E09_of_real_laplace
#print axioms FrontierPrime.Expanded.E09_of_theta
#print axioms FrontierPrime.Expanded.E09_family_of_theta
#print axioms FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_THETA
