import FRONTIER_PRIME.Euler.MomentLaw

/-! Exponential weighting turns an average of translates into a convolution
of the two weighted factors. The averaging measure need only be s-finite. -/

namespace FrontierPrime.Expanded
open MeasureTheory Filter
set_option autoImplicit false

noncomputable def averageKernel (k : ℝ → ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u, k (t - u) ∂ν

theorem average_kernel_measurable {k : ℝ → ℝ} (ν : Measure ℝ) [SFinite ν]
    (hm : Measurable k) : Measurable (averageKernel k ν) := by
  have h : Measurable (fun p : ℝ × ℝ => k (p.1 - p.2)) :=
    hm.comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem average_kernel_nonneg {k : ℝ → ℝ} (ν : Measure ℝ)
    (hk : ∀ t, 0 ≤ k t) (t : ℝ) : 0 ≤ averageKernel k ν t :=
  integral_nonneg (fun u => hk (t - u))

theorem average_kernel_moment {k : ℝ → ℝ} {ν : Measure ℝ} [SFinite ν] {x : ℝ}
    (hm : Measurable k) (hk : Integrable (fun t => k t * Real.exp (x * t)))
    (hi : Integrable (fun u => Real.exp (x * u)) ν) :
    Integrable (fun t => averageKernel k ν t * Real.exp (x * t)) ∧
      (∫ t, averageKernel k ν t * Real.exp (x * t)) =
        (∫ t, k t * Real.exp (x * t)) * (∫ u, Real.exp (x * u) ∂ν) := by
  let F : ℝ → ℝ := fun u => Real.exp (x * u)
  let G : ℝ → ℝ := fun t => k t * Real.exp (x * t)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have he (t : ℝ) :
      averageKernel k ν t * Real.exp (x * t) = convolution F G L ν t := by
    rw [averageKernel, ← integral_mul_const, convolution_def]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    change k (t - u) * Real.exp (x * t) =
      Real.exp (x * u) * (k (t - u) * Real.exp (x * (t - u)))
    rw [mul_left_comm (Real.exp (x * u)), ← Real.exp_add,
      show x * u + x * (t - u) = x * t by ring]
  have hF : Measurable F := by
    unfold F
    fun_prop
  constructor
  · refine ⟨((average_kernel_measurable ν hm).mul hF).aestronglyMeasurable, ?_⟩
    simp_rw [he]
    exact (hi.convolution_integrand L hk).integral_prod_left.hasFiniteIntegral
  · simp_rw [he]
    rw [mul_comm (∫ t, k t * Real.exp (x * t))]
    exact integral_convolution L hi hk

end FrontierPrime.Expanded
