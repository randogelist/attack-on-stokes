import FRONTIER_PRIME.Euler.ThetaKernel

/-! The second exponential moment dominates the translated gamma kernels
locally uniformly in the translation parameter. -/

namespace FrontierPrime.Expanded
open MeasureTheory Filter
set_option autoImplicit false

theorem gammaKernel_continuous (b : ℝ) : Continuous (gammaKernel b) := by
  unfold gammaKernel
  simp only [div_eq_mul_inv]
  fun_prop

private theorem twice_le_exp (s : ℝ) : 2 * s ≤ Real.exp s := by
  have he : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [he]
  nlinarith only [Real.add_one_le_exp (s / 2), sq_nonneg (Real.exp (s / 2) - 2)]

theorem gammaKernel_bound {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (s : ℝ) :
    gammaKernel b s ≤ b⁻¹ * Real.exp (-(2 * s)) := by
  have h : 2 * s ≤ Real.exp (s / b) := by
    rcases le_total 0 s with hs | hs
    · have hdiv : s ≤ s / b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hs hb1)
      exact (twice_le_exp s).trans (Real.exp_le_exp.mpr hdiv)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hs).trans
        (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) (inv_nonneg.mpr hb.le)

/-- A single integrable majorant works on the entire ray t ≥ a. -/
theorem gammaKernel_translate_bound {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {a t : ℝ} (ht : a ≤ t) (u : ℝ) :
    ‖gammaKernel b (t - u)‖ ≤ (b⁻¹ * Real.exp (-(2 * a))) * Real.exp (2 * u) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hb _), mul_assoc, ← Real.exp_add]
  refine (gammaKernel_bound hb hb1 _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hb.le))
  linarith only [ht]

theorem gammaKernel_translate_integrable {ν : Measure ℝ} {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hν : Integrable (fun u => Real.exp (2 * u)) ν)
    (t : ℝ) : Integrable (fun u => gammaKernel b (t - u)) ν := by
  have hc : Continuous (fun u => gammaKernel b (t - u)) :=
    (gammaKernel_continuous b).comp (show Continuous (fun u : ℝ => t - u) by fun_prop)
  exact (hν.const_mul (b⁻¹ * Real.exp (-(2 * t)))).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (gammaKernel_translate_bound hb hb1 (le_refl t)))

theorem average_gamma_continuous {ν : Measure ℝ} {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hν : Integrable (fun u => Real.exp (2 * u)) ν) :
    Continuous (averageKernel (gammaKernel b) ν) := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold averageKernel
  refine continuousAt_of_dominated (μ := ν) (F := fun y u => gammaKernel b (y - u))
    ?_ ?_ (hν.const_mul (b⁻¹ * Real.exp (-(2 * (t - 1))))) ?_
  · exact Eventually.of_forall fun y =>
      (gammaKernel_translate_integrable hb hb1 hν y).aestronglyMeasurable
  · filter_upwards [Ici_mem_nhds (show t - 1 < t by linarith)] with y hy
    exact Eventually.of_forall (gammaKernel_translate_bound hb hb1 (show t - 1 ≤ y from hy))
  · refine Eventually.of_forall fun u => ?_
    have hc : Continuous (fun y => gammaKernel b (y - u)) :=
      (gammaKernel_continuous b).comp (show Continuous (fun y : ℝ => y - u) by fun_prop)
    exact hc.continuousAt

theorem thetaKernel_continuous (K : Type) [Field K] [NumberField K] (r c : ℕ) (δ : ℝ) :
    Continuous (thetaKernel K r c δ) := by
  unfold thetaKernel
  split
  · exact average_gamma_continuous one_pos le_rfl
      (idealGamma_spec K 0 (c - 1) (δ - 2 * Real.log (2 * Real.pi)) 2 le_rfl).1
  · exact average_gamma_continuous (b := 1 / 2) (by norm_num) (by norm_num)
      (idealGamma_spec K (r - 1) c (δ - Real.log Real.pi) 2 le_rfl).1

end FrontierPrime.Expanded
