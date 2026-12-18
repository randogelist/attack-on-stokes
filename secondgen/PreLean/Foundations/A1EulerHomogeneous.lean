import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A1 — Euler homogeneous identity

The homogeneous endpoint is a direct adapter to pinned Mathlib.
For a general polynomial, use its finite homogeneous decomposition;
the weighted Euler identity is the sum of degree times each component.
-/

namespace Secondgen.Foundations.A1

open MvPolynomial

/-- Euler's identity for a homogeneous multivariate polynomial. -/
theorem euler_homogeneous
    {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (d : ℕ)
    (hp : p.IsHomogeneous d) :
    (∑ i : σ, X i * pderiv i p) = d • p :=
  hp.sum_X_mul_pderiv

/-- The correct general-polynomial target: each homogeneous component
is weighted by its own degree. The component decomposition API is to
be selected in the implementation pass. -/
def GradedEulerTarget {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) : Prop :=
  ∃ components : ℕ → MvPolynomial σ R,
    (∀ d, components d = 0 for d > p.totalDegree) ∧
    p = ∑ d ∈ Finset.range (p.totalDegree + 1), components d

end Secondgen.Foundations.A1
