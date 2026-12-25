import Spine.PAP687.TensorGram

/-!
PAP-687 prelean: product of local quadratic energies for a
separated CRT coefficient vector.

This is the separated-vector case; a general coefficient packet
must first be decomposed into separated components or estimated
by the global operator norm.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Local quadratic energy for one finite kernel. -/
def localQuadraticEnergy
    (K : A → A → ℂ) (u : A → ℂ) : ℂ :=
  ∑ a : A, ∑ a' : A, u a * K a a' * star (u a')

/-- Tensor quadratic energy factorizes for separated coefficients. -/
theorem tensorSeparatedEnergy_factor
    (K₁ : A → A → ℂ) (K₂ : B → B → ℂ)
    (u : A → ℂ) (v : B → ℂ) :
    (∑ x : A × B, ∑ y : A × B,
      tensorSeparatedVector u v x *
        tensorKernel K₁ K₂ x y *
        star (tensorSeparatedVector u v y)) =
      localQuadraticEnergy K₁ u * localQuadraticEnergy K₂ v := by
  simpa [localQuadraticEnergy] using
    tensorKernel_quadratic_separated K₁ K₂ u v

end Erdos687Jacobs.Spine.PAP687
