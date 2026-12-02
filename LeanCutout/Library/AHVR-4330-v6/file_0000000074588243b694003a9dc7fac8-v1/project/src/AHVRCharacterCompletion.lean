import RiemannHypothesis.Xi.FunctionalEquation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The completed character L-function and its logarithmic derivative. -/

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- Normalization intended for primitive characters. -/
def completion (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then OverflowResidueRH.entireRiemannXi s
    else (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

theorem completion_differentiable (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have hbranch : completion χ = OverflowResidueRH.entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
    rw [hbranch]
    exact OverflowResidueRH.entireRiemannXi_differentiable
  · have hbranch : completion χ =
        fun s : ℂ => (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    have hpow : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ (z / 2)) :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow (.inl (NeZero.ne (N : ℂ)))
    rw [hbranch]
    exact hpow.mul (DirichletCharacter.differentiable_completedLFunction hχ)

/-- The completion is nonzero at one, including the regularized principal value. -/
theorem completion_one_ne_zero (χ : DirichletCharacter ℂ N) : completion χ 1 ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simp [completion, hχ, OverflowResidueRH.entireRiemannXi]
  · have hL := χ.LFunction_ne_zero_of_one_le_re (s := 1) (.inl hχ) (by simp)
    have hcompleted : χ.completedLFunction 1 ≠ 0 := by
      intro hz
      apply hL
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (.inl one_ne_zero),
        hz, zero_div]
    simp only [completion, if_neg hχ]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))) hcompleted

end AHVR.Character

namespace AHVR

variable {N : ℕ} [NeZero N]

def characterResponse (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv (Character.completion χ) s / Character.completion χ s

end AHVR
