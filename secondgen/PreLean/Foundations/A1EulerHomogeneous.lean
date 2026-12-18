import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A1 — Euler homogeneous identity

Reusable adapter to the pinned Mathlib theorem. No new axiom or analytic
assumption is introduced.
-/

namespace Secondgen.Foundations.A1

open MvPolynomial

/-- Euler's identity for a homogeneous multivariate polynomial over a
commutative semiring with a finite variable type. -/
theorem euler_homogeneous
    {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (d : ℕ)
    (hp : p.IsHomogeneous d) :
    (∑ i : σ, X i * pderiv i p) = d • p :=
  hp.sum_X_mul_pderiv

end Secondgen.Foundations.A1
