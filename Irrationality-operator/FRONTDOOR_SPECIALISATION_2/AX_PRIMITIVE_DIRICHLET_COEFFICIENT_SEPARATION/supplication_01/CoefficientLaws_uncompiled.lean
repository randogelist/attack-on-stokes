import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_01.SubAxiom_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! AX02 native sub-axiom discharge candidate. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Total division gives zero even at modulus one. -/
theorem ax02_coefficient_zero (i : DirichletLIndex) :
    dirichletCoefficient i 0 = 0 := by
  simp [dirichletCoefficient, pow_succ]

theorem ax02_coefficient_one (i : DirichletLIndex) :
    dirichletCoefficient i 1 = 1 := by
  simp [dirichletCoefficient]

/-- Complete multiplicativity, including zero arguments. -/
theorem ax02_coefficient_mul (i : DirichletLIndex) (m n : ℕ) :
    dirichletCoefficient i (m * n) =
      dirichletCoefficient i m * dirichletCoefficient i n := by
  simp only [dirichletCoefficient, Nat.cast_mul, map_mul, mul_pow,
    div_eq_mul_inv, mul_inv_rev] <;> ac_rfl

/-- The first frozen local obligation is supplied by the actual coefficient laws. -/
theorem ax02_sub01_native : AX02_SUB01_COEFFICIENT_LAWS :=
  ⟨ax02_coefficient_zero, ax02_coefficient_one, ax02_coefficient_mul⟩

end NumberTheory.FrontdoorSpecialisation2
