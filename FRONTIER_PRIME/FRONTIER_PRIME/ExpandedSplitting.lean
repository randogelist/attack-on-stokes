import FRONTIER_PRIME.Expanded
import FRONTIER_PRIME.SplittingCriterion.Criterion

namespace FrontierPrime.Expanded

/-- Identify the two presentations of the entire defining polynomial family
before transporting the associated splitting field and its instances. -/
theorem definingPolynomial_eq : definingPolynomial = FrontierPrime.kummerPolynomial := by
  funext m n
  unfold definingPolynomial FrontierPrime.kummerPolynomial
  rw [map_one]

theorem degreeK_eq : degreeK = FrontierPrime.ES.degreeK := by
  delta degreeK
  delta KField
  rw [definingPolynomial_eq] <;> rfl

theorem logDiscK_eq : logDiscK = FrontierPrime.ES.logDiscK := by
  delta logDiscK
  delta kFieldNumberField
  delta KField
  rw [definingPolynomial_eq] <;> rfl

theorem fullySplit_eq : fullySplit = FrontierPrime.ES.fullySplit := by
  delta fullySplit
  rw [degreeK_eq]
  delta primesAbove
  delta KField
  rw [definingPolynomial_eq] <;> rfl

theorem E05_closed : E05_SplittingCriterion := by
  unfold E05_SplittingCriterion
  rw [fullySplit_eq]
  exact FrontierPrime.SC.criterion

end FrontierPrime.Expanded
