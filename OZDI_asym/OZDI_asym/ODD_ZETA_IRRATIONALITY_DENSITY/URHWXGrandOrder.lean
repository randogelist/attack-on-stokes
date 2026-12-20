import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCompleted
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCounts

/-!
# Growth before translation and normalization

A bound on the original entire function in the s coordinate suffices.
Both the translation and the division by its value at 3 can be absorbed
in a new constant without changing the exponent.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Completed

variable {Z : ℂ → Prop} (A : Completed Z)

def OrderBound : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 1 ≤ θ ∧ θ < 2 ∧
    ∀ s : ℂ, ‖A.value s‖ ≤ Real.exp (C * (1 + ‖s‖)^θ)

theorem growth (h : A.OrderBound) : A.completion.Growth := by
  obtain ⟨C, θ, hC, hθ, hlt, hb⟩ := h
  let B := ‖A.value 3‖⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (norm_nonneg _)
  have ht : 0 ≤ θ := zero_le_one.trans hθ
  refine A.completion.growth_of_order
    (C := C * (4 : ℝ)^θ + B) (by positivity) hθ hlt ?_
  intro w
  have hs : 1 + ‖3 + w‖ ≤ 4 * (1 + ‖w‖) := by
    have hu := norm_add_le (3 : ℂ) w
    rw [Complex.norm_ofNat] at hu
    linarith [norm_nonneg w]
  have hshift : ‖A.value (3+w)‖ ≤ Real.exp (C * (4 : ℝ)^θ * (1 + ‖w‖)^θ) := by
    refine (hb (3+w)).trans (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs ht) hC).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ 1 + ‖w‖), mul_assoc]
  have hscale : B ≤ Real.exp (B * (1 + ‖w‖)^θ) := by
    have hh : 1 ≤ (1 + ‖w‖)^θ :=
      Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) ht
    exact (le_mul_of_one_le_right hB hh).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [A.shifted_value, norm_div, div_eq_mul_inv, add_mul, Real.exp_add]
  exact mul_le_mul hshift hscale hB (Real.exp_pos _).le

theorem readings (h : A.OrderBound) :
    A.completion.FullExpansion ∧ A.completion.CompactLimits A.data.stat :=
  A.localEuler.readings_of_growth (A.growth h)

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
