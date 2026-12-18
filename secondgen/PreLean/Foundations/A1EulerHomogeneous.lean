import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A1 — Euler homogeneous identity

The homogeneous endpoint is a direct adapter to pinned Mathlib.
For a general polynomial, use its finite homogeneous decomposition;
the weighted Euler identity is the sum of degree times each component.
-/

namespace Secondgen.Foundations.A1

open MvPolynomial

theorem euler_homogeneous
    {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (d : ℕ)
    (hp : p.IsHomogeneous d) :
    (∑ i : σ, X i * pderiv i p) = d • p :=
  hp.sum_X_mul_pderiv

/-- General-polynomial graded Euler decomposition target. -/
def GradedEulerTarget {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) : Prop :=
  ∃ components : ℕ → MvPolynomial σ R,
    (∀ d, (components d).IsHomogeneous d) ∧
    (∀ d, p.totalDegree < d → components d = 0) ∧
    p = ∑ d ∈ Finset.range (p.totalDegree + 1), components d

end Secondgen.Foundations.A1
