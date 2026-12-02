import AHVRCharacterCompletion
import RiemannHypothesis.Xi.RiemannHypothesisBridge

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- In the critical strip every primitive L-zero is a zero of the selected
entire completion. This direction uses the functional definitions alone. -/
theorem completion_eq_zero_of_LFunction_eq_zero {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hprim : χ.IsPrimitive) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : completion χ s = 0 := by
  classical
  have h0 : s ≠ 0 := by rintro rfl; simpa using hs0
  have h1 : s ≠ 1 := by rintro rfl; simpa using hs1
  by_cases hχ : χ = 1
  · subst χ
    have hN : N = 1 := by
      have h := (DirichletCharacter.isPrimitive_def _).mp hprim
      rwa [DirichletCharacter.conductor_one, eq_comm] at h
    subst N
    simp only [completion, if_pos rfl]
    apply (OverflowResidueRH.entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero h0 h1
      (Complex.Gammaℝ_ne_zero_of_re_pos hs0)).mpr
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  · have hGamma : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
      · rw [ho.gammaFactor_def]
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.one_re]
        linarith
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0)] at hz
    simp only [completion, if_neg hχ, (div_eq_zero_iff.mp hz).resolve_right hGamma, mul_zero]

end AHVR.Character
