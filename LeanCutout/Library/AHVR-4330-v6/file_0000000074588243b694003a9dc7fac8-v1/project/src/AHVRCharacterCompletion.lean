import RiemannHypothesis.Xi.Entire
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
  change Differentiable ℂ (fun s => completion χ s)
  by_cases hχ : χ = 1
  · simpa only [completion, if_pos hχ] using OverflowResidueRH.entireRiemannXi_differentiable
  · simp only [completion, if_neg hχ]
    exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (.inl (NeZero.ne (N : ℂ)))).mul
      (DirichletCharacter.differentiable_completedLFunction hχ)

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

theorem gammaFactor_ne_zero {s : ℂ} (χ : DirichletCharacter ℂ N) (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)

def poleFactor (q : ℕ) (s : ℂ) : ℂ := if q = 1 then (1 / 2) * s * (s - 1) else 1

/-- The nonvanishing factor relating the primitive completion to the L-function
at regular points of the right half-plane. -/
def completionFactor (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  poleFactor N s * (N : ℂ) ^ (s / 2) * χ.gammaFactor s

theorem completionFactor_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) : completionFactor χ s ≠ 0 := by
  have hp : poleFactor N s ≠ 0 := by
    unfold poleFactor
    split
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ne_zero_of_re_pos hs)) (sub_ne_zero.mpr h1)
    · exact one_ne_zero
  exact mul_ne_zero (mul_ne_zero hp (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))))
    (gammaFactor_ne_zero χ hs)

theorem completion_eq_factor_mul_LFunction (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    completion χ s = completionFactor χ s * χ.LFunction s := by
  classical
  have h0 := Complex.ne_zero_of_re_pos hs
  by_cases hc : χ = 1
  · subst χ
    have hN : N = 1 := by
      simpa only [DirichletCharacter.conductor_one] using (show (1 : DirichletCharacter ℂ N).conductor = N from hp).symm
    subst N
    have he : (1 : DirichletCharacter ℂ 1).Even := by
      change (1 : DirichletCharacter ℂ 1) (-1) = 1
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    rw [completion, if_pos rfl, completionFactor, poleFactor, if_pos rfl,
      he.gammaFactor_def, Nat.cast_one, Complex.one_cpow, mul_one, DirichletCharacter.LFunction_modOne_eq,
      OverflowResidueRH.entireRiemannXi_eq_completedRiemannZeta h0 h1,
      OverflowResidueRH.completedRiemannZeta_eq_GammaReal_mul_riemannZeta h0 (Complex.Gammaℝ_ne_zero_of_re_pos hs)]
    ring
  · have hq : N ≠ 1 := fun h => hc (χ.level_one' h)
    have hF := (eq_div_iff (gammaFactor_ne_zero χ hs)).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0))
    rw [completion, if_neg hc, completionFactor, poleFactor, if_neg hq, one_mul, ← hF]
    ring

end AHVR.Character

namespace AHVR

variable {N : ℕ} [NeZero N]

def characterResponse (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv (Character.completion χ) s / Character.completion χ s

end AHVR
