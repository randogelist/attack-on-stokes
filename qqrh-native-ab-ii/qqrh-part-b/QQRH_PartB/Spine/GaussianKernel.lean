import QQRH_PartB.Spine.Rounding

/-! The score weight, its regularity and the integral of the wider Gaussian. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

def primeCut (m : ℕ) : ℝ := ((2 ^ (4 * m ^ 2) : ℕ) : ℝ)

def gaussWeight (m h : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  Real.exp (-((Real.log x - center m h b) ^ 2) / (4 * heatTime h)) /
    Real.sqrt (4 * Real.pi * heatTime h * x)

theorem gaussWeight_smooth (m h : ℕ) (b : Bool) :
    ContDiffOn ℝ 1 (gaussWeight m h b) (Set.Ioi 0) := by
  have ht : 0 < heatTime h := by
    unfold heatTime timeParam
    positivity
  intro x hx
  have hx' : 0 < x := hx
  apply ContDiffAt.contDiffWithinAt
  unfold gaussWeight
  fun_prop (disch := positivity)

theorem gaussWeight_deriv_continuous (m h : ℕ) (b : Bool) :
    ContinuousOn (deriv (gaussWeight m h b)) (Set.Ioi 0) :=
  (gaussWeight_smooth m h b).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

/-- Twice the variance of the score bell, with the original normalization. -/
def wide (t y u : ℝ) : ℝ :=
  Real.exp (-(1 / (8 * t)) * (u - y) ^ 2) / Real.sqrt (4 * Real.pi * t)

theorem wide_integral {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (wide t y) ∧ (∫ u : ℝ, wide t y u) = Real.sqrt 2 := by
  let c := 1 / (8 * t)
  have hc : 0 < c := by unfold c; positivity
  constructor
  · exact ((integrable_exp_neg_mul_sq hc).comp_sub_right y).div_const _
  · unfold wide
    rw [integral_div]
    have hi := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => Real.exp (-c * u ^ 2)) y
    rw [hi, integral_gaussian]
    have heq : Real.pi / c = 2 * (4 * Real.pi * t) := by
      unfold c
      field_simp
      <;> ring
    rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_div_cancel_right₀ _ (by positivity)

end
end QQRHPrimeRootArithmetic.PartB
