import Spine.SunArcTransfer

namespace SteklovOdd

open Set MeasureTheory

theorem SunArcMoments.length {Γ : Set ℝ} {a b β α : ℝ} (h : SunArcMoments Γ a b β)
    (hα : 0 < α) (hv : volume Γ = ENNReal.ofReal (2*Real.pi*α)) :
    a + b = Real.pi * α := by
  have hh := h (fun _ => 1) continuous_const (fun _ => rfl)
  rw [setIntegral_const, intervalIntegral.integral_const, intervalIntegral.integral_const,
    measureReal_def, hv, ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos hα).le] at hh
  simp only [smul_eq_mul, mul_one] at hh
  linarith only [hh]

#print axioms SunArcMoments.length

end SteklovOdd
