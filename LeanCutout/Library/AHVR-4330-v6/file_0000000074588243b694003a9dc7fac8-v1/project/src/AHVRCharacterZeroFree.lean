import Main
import AHVRCharacterCompletion
import RiemannHypothesis.Xi.RiemannHypothesisBridge

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- Compact GRH gives nonvanishing of the selected entire function throughout
the right half-plane, including the regularized principal value at s = 1. -/
theorem completion_ne_zero_right (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : completion χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simp only [completion, if_pos hχ]
    intro hz
    have hline :=
      (OverflowResidueRH.riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line.mp
        _root_.riemannHypothesis) s hz
    exact hs.ne' hline
  · simp only [completion, if_neg hχ]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))) ?_
    intro hz
    apply _root_.LFunction_ne_zero_of_half_lt_re N χ s hs (.inl hχ)
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
      hz, zero_div]

end AHVR.Character
