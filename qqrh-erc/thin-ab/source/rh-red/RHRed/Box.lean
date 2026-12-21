import Mathlib.NumberTheory.LSeries.DirichletContinuation
import DonorReciprocal

/-! The finite set and multiplicities used by the truncated formula at
    conductor one. No zero location estimate is built into the definitions. -/

noncomputable section
namespace RHRed.Box

abbrev principal : DirichletCharacter ℂ 1 := 1

theorem primitive_one : principal.IsPrimitive :=
  DirichletCharacter.isPrimitive_one_level_one

def zeros (T : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < T ∧
    DirichletCharacter.LFunction principal z = 0}

def mult (z : ℂ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction principal) z : ℝ)

def weight (z : ℂ) : ℝ := mult z / ‖z‖ / ‖z + 1‖

def wave (z : ℂ) (u : ℝ) : ℂ := (mult z : ℂ) * ((u : ℂ) ^ z / z)

theorem zeros_finite {T : ℝ} (hT : 2 ≤ T) : (zeros T).Finite := by
  obtain ⟨_, _, h⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  exact (h 1 principal primitive_one T T hT le_rfl).1

theorem mult_nonneg (z : ℂ) : 0 ≤ mult z := Nat.cast_nonneg _

end RHRed.Box
end
