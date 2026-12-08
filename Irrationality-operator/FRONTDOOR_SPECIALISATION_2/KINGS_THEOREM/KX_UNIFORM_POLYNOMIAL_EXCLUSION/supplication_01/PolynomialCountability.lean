import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- In pinned Mathlib 4.33, AddMonoidAlgebra is a structure, not
definitionally equal to Finsupp. Use its actual coefficient injection. -/
theorem kx05_polynomial_countable (K : Type*) [Field K] [Countable K] :
    Countable (MvPolynomial DirichletLIndex K) := by
  let f : MvPolynomial DirichletLIndex K → ((DirichletLIndex →₀ ℕ) →₀ K) :=
    AddMonoidAlgebra.coeff
  have hf : Function.Injective f := AddMonoidAlgebra.coeff_injective
  exact hf.countable

theorem kx05_coefficient_map_ne_zero (K : Type*) [Field K] [Algebra K ℂ]
    (P : MvPolynomial DirichletLIndex K) (hP : P ≠ 0) :
    MvPolynomial.map (algebraMap K ℂ) P ≠ 0 := by
  intro hz
  apply hP
  apply MvPolynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
  simpa using hz

end NumberTheory.FrontdoorSpecialisation2.Kings
