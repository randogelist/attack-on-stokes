import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.BilinearMap

/-! Algebra of restriction maps, independent of the periodic spectral model. -/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine.Windows
noncomputable section
set_option autoImplicit false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Transport the linearized term through a map preserving the quadratic term. -/
theorem map_sub_two {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : X →L[ℝ] Z) (e d : X) (r : Z) (hd : p d = r) :
    p (e - (2 : ℝ) • d) = p e - (2 : ℝ) • r := by
  rw [map_sub, map_smul, hd]

theorem map_sub_pair {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : X →L[ℝ] Z) (e a b : X) (r : Z) (hs : b = a) (ha : p a = r) :
    p (e - (a + b)) = p e - (2 : ℝ) • r := by
  rw [hs, ← two_smul ℝ]
  exact map_sub_two p e a r ha

/-- If the restrictions separate points, the two linearity laws in each
argument can be checked in the window spaces alone. -/
def liftBilinear {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace ℝ (Y n)] (p : ∀ n, X →L[ℝ] Y n)
    (sep : ∀ x y : X, (∀ n, p n x = p n y) → x = y)
    (B : ∀ n, Y n →L[ℝ] Y n →L[ℝ] Y n) (F : X → X → X)
    (law : ∀ x y n, p n (F x y) = B n (p n x) (p n y)) :
    X →ₗ[ℝ] X →ₗ[ℝ] X := by
  refine LinearMap.mk₂ ℝ F ?_ ?_ ?_ ?_
  · intro x y z
    apply sep
    intro n
    simp only [law, map_add, ContinuousLinearMap.add_apply]
  · intro c x y
    apply sep
    intro n
    simp only [law, map_smul, ContinuousLinearMap.smul_apply]
  · intro x y z
    apply sep
    intro n
    simp only [law, map_add]
  · intro c x y
    apply sep
    intro n
    simp only [law, map_smul]

end
end AttackOnStokes.Bridges.O4PeriodicHalfLine.Windows
