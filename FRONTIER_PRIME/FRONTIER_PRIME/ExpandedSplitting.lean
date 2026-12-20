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
  funext m n
  let d : Polynomial ℚ → ℕ := fun p =>
    letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
    Module.finrank ℚ p.SplittingField
  exact congrArg d (congrFun (congrFun definingPolynomial_eq m) n)

theorem logDiscK_eq : logDiscK = FrontierPrime.ES.logDiscK := by
  funext m n
  let d : Polynomial ℚ → ℝ := fun p =>
    letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
    Real.log |(NumberField.discr p.SplittingField : ℝ)|
  exact congrArg d (congrFun (congrFun definingPolynomial_eq m) n)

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
