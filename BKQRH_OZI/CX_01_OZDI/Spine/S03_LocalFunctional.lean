import CX_01_OZDI.Spine.S02_DirichletGradient
noncomputable section
namespace CX01OZDI
def PFunctional (p : Poly) (z : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient p n / (1 - z / (((n : ℂ) + 1)^2))
def FunctionalRigidity : Prop :=
  ∀ p : Poly, Relation p → ∀ z : ℂ, 0 < z.im → PFunctional p z = PFunctional p Complex.I
end CX01OZDI

namespace CX01OZDI
-- R6: weaker sufficient admission; no claim that frozen CX_01 implies it.
def BoundaryBounded : Prop :=
  ∀ p : Poly, Relation p → ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖PFunctional p ((((n : ℂ) + 1)^2) + (y : ℂ) * Complex.I)‖ ≤ C

theorem bounded_of_rigidity (h : FunctionalRigidity) : BoundaryBounded := by
  intro p hp n
  refine ⟨‖PFunctional p Complex.I‖, norm_nonneg _, ?_⟩
  intro y hy _
  have hz : 0 < ((((n : ℂ) + 1)^2) + (y : ℂ) * Complex.I).im := by
    simp [pow_two, Complex.add_im, Complex.mul_im, hy]
  rw [h p hp _ hz]
end CX01OZDI
