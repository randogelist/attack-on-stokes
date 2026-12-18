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

/-- The actual homogeneous components witness the finite decomposition. -/
theorem gradedEulerTarget {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) : GradedEulerTarget p := by
  refine ⟨fun d => homogeneousComponent d p, ?_, ?_, (sum_homogeneousComponent p).symm⟩
  · intro d
    exact homogeneousComponent_isHomogeneous d p
  · intro d hd
    exact homogeneousComponent_eq_zero d p hd

/-- The Euler operator acts by the degree on each component of an arbitrary p. -/
theorem euler_graded {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) :
    (∑ i : σ, X i * pderiv i p) =
      ∑ d ∈ Finset.range (p.totalDegree + 1), d • homogeneousComponent d p := by
  calc
    (∑ i : σ, X i * pderiv i p) =
        ∑ i : σ, X i * pderiv i
          (∑ d ∈ Finset.range (p.totalDegree + 1), homogeneousComponent d p) := by
            simp only [sum_homogeneousComponent]
    _ = ∑ d ∈ Finset.range (p.totalDegree + 1),
          ∑ i : σ, X i * pderiv i (homogeneousComponent d p) := by
            simp only [map_sum, Finset.mul_sum]
            exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact euler_homogeneous _ d (homogeneousComponent_isHomogeneous d p)

end Secondgen.Foundations.A1
