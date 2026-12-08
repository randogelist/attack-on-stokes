import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.SUB_PACKAGE_MAIN
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx05_polynomial_countable (K : Type*) [Field K] [Countable K] :
    Countable (MvPolynomial DirichletLIndex K) := by
  change Countable ((DirichletLIndex →₀ ℕ) →₀ K)
  infer_instance

theorem kx05_coefficient_map_ne_zero (K : Type*) [Field K] [Algebra K ℂ]
    (P : MvPolynomial DirichletLIndex K) (hP : P ≠ 0) :
    MvPolynomial.map (algebraMap K ℂ) P ≠ 0 := by
  intro hz
  apply hP
  apply MvPolynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
  simpa using hz

end NumberTheory.FrontdoorSpecialisation2.Kings
