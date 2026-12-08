import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».Endpoint
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Characteristic-zero algebra lemma: a nonzero polynomial is a nonzero
constant or has a nonzero partial derivative of smaller total degree. -/
def DerivativeDescent : Prop :=
  ∀ P : ComplexPolynomial, P ≠ 0 →
    (∃ a : ℂ, a ≠ 0 ∧ P = MvPolynomial.C a) ∨
    (∃ i : DirichletLIndex, MvPolynomial.pderiv i P ≠ 0 ∧
      (MvPolynomial.pderiv i P).totalDegree < P.totalDegree)

end NumberTheory.FrontdoorSpecialisation2.Kings
