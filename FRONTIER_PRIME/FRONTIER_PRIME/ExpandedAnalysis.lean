import FRONTIER_PRIME.ExpandedReduction
import FRONTIER_PRIME.ExpandedAxis
import FRONTIER_PRIME.AxisUnit

namespace FrontierPrime.Expanded
set_option autoImplicit false

theorem E12_of_E10 (h : E10_Family) : E12_UniformPsi := by
  apply E12_UniformPsi_eq.mpr
  apply FrontierPrime.FRONTIER_PRIME_UNIFORM_PSI
  apply FrontierPrime.FRONTIER_PRIME_IDENTITIES_IFF_AXIS.mpr
  revert h
  delta E10_Family
  delta E10_AxisIdentity
  delta rCount cCount logDiscK zeroValue eulerTerm
  delta ZeroIndex primesAbove inertiaDegree
  try delta kFieldNumberField
  delta KField
  simp only [definingPolynomial_eq]
  exact fun h => h

theorem FRONTIER_PRIME_FINAL_OF_E09 (h : E09_Family) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E12 (E12_of_E10 (E10_family_of_E09 h))

end FrontierPrime.Expanded
