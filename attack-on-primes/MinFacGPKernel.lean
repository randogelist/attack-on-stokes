import MinFacGP
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic

/-!
# Positive-semidefinite divisor GP kernel

This module supplies the kernel-level analytical justification for the
universal `minFac` construction.  For each integer `N`, the exponential
feature map takes values in the finite Euclidean space indexed by the
nontrivial divisors of `N`.  The divisor kernel is exactly the Gram kernel of
those feature vectors, hence every finite evaluation matrix is positive
semidefinite.

No arithmetic example, selected prime, search order, or computational claim is
introduced.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators InnerProductSpace

namespace MinFacGP
namespace Analytic

/-- Finite coordinate type carried by the nontrivial-divisor spectrum. -/
abbrev DivisorIndex (N : ℕ) := {q : ℕ // q ∈ divisorSupport N}

/-- Exponential divisor feature as a vector in its finite Euclidean space. -/
def featureVector (N : ℕ) (s : ℝ) : EuclideanSpace ℝ (DivisorIndex N) :=
  WithLp.toLp 2 (fun q : DivisorIndex N => feature s q.1)

/-- The arithmetic kernel is the inner product of the divisor feature vectors. -/
theorem kernel_eq_inner_featureVector (N : ℕ) (s t : ℝ) :
    kernel N s t = ⟪featureVector N s, featureVector N t⟫_ℝ := by
  classical
  simpa [kernel, featureVector, PiLp.inner_apply, RCLike.inner_apply] using
    (Finset.sum_subtype (divisorSupport N) (fun _ => Iff.rfl)
      (fun q : DivisorIndex N => feature s q.1 * feature t q.1))

/-- Finite evaluation matrix of the divisor kernel. -/
def kernelMatrix {ι : Type*} (N : ℕ) (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => kernel N (s i) (s j)

/-- Every evaluation matrix is literally a Gram matrix. -/
theorem kernelMatrix_eq_gram {ι : Type*} (N : ℕ) (s : ι → ℝ) :
    kernelMatrix N s =
      Matrix.gram ℝ (fun i => featureVector N (s i)) := by
  ext i j
  exact kernel_eq_inner_featureVector N (s i) (s j)

/-- Positive semidefiniteness for an arbitrary finite parameter family. -/
theorem kernelMatrix_posSemidef {ι : Type*} [Finite ι]
    (N : ℕ) (s : ι → ℝ) :
    Matrix.PosSemidef (kernelMatrix N s) := by
  rw [kernelMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ (fun i => featureVector N (s i))

/-- Finite-family definition of a positive-semidefinite real kernel. -/
def IsPositiveSemidefiniteKernel (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (s : Fin n → ℝ),
    Matrix.PosSemidef (Matrix.of fun i j => K (s i) (s j))

/-- The divisor kernel is positive semidefinite for every integer `N`. -/
theorem kernel_isPositiveSemidefinite (N : ℕ) :
    IsPositiveSemidefiniteKernel (kernel N) := by
  intro n s
  exact kernelMatrix_posSemidef N s

/-- Complete covariance-kernel interface: symmetry plus positive semidefiniteness. -/
def IsCovarianceKernel (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ s t, K s t = K t s) ∧ IsPositiveSemidefiniteKernel K

/-- The universal divisor kernel is a covariance kernel. -/
theorem DIVISOR_GP_COVARIANCE_KERNEL (N : ℕ) :
    IsCovarianceKernel (kernel N) :=
  ⟨kernel_symm N, kernel_isPositiveSemidefinite N⟩

end Analytic
end MinFacGP
