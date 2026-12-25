import Mathlib

/-!
PAP-687 prelean: tensor factorization of finite local Gram kernels.

This is the algebraic CRT tensor receiver. The arithmetic
identification of each local factor with the PAP Ramanujan kernel
is supplied separately.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Product kernel built from two local kernels. -/
def tensorKernel
    (K₁ : A → A → ℂ) (K₂ : B → B → ℂ)
    (x x' : A × B) : ℂ :=
  K₁ x.1 x'.1 * K₂ x.2 x'.2

/-- Tensor-product quadratic form on a separated coefficient vector. -/
def tensorSeparatedVector
    (u : A → ℂ) (v : B → ℂ) : A × B → ℂ :=
  fun x => u x.1 * v x.2

/-- Exact tensor Gram factorization for a separated vector. -/
theorem tensorKernel_quadratic_separated
    (K₁ : A → A → ℂ) (K₂ : B → B → ℂ)
    (u : A → ℂ) (v : B → ℂ) :
    (∑ x : A × B, ∑ y : A × B,
      tensorSeparatedVector u v x *
        tensorKernel K₁ K₂ x y *
        star (tensorSeparatedVector u v y)) =
      (∑ a : A, ∑ a' : A,
        u a * K₁ a a' * star (u a')) *
      (∑ b : B, ∑ b' : B,
        v b * K₂ b b' * star (v b')) := by
  classical
  simp [tensorSeparatedVector, tensorKernel, Finset.sum_product,
    mul_assoc, mul_left_comm, mul_comm]

/-- A finite product of local scalar eigenvalues is the eigenvalue
of a separated tensor eigenvector. -/
theorem tensorEigenvalue_mul
    (λ₁ λ₂ : ℂ) (u : A → ℂ) (v : B → ℂ)
    (T₁ : (A → ℂ) → A → ℂ) (T₂ : (B → ℂ) → B → ℂ)
    (h₁ : ∀ a, T₁ u a = λ₁ * u a)
    (h₂ : ∀ b, T₂ v b = λ₂ * v b) :
    ∀ x : A × B,
      T₁ u x.1 * T₂ v x.2 =
        (λ₁ * λ₂) * tensorSeparatedVector u v x := by
  intro x
  rw [h₁, h₂]
  simp [tensorSeparatedVector, mul_assoc]

end Erdos687Jacobs.Spine.PAP687
