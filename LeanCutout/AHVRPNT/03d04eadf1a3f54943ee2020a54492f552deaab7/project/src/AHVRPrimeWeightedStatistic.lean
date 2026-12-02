import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

def weightedStatistic (r : ℝ → ℝ) (f : C_c(ℝ, ℝ)) : ℝ :=
  Real.pi⁻¹ * ∫ t, f t * r t

/-- Uniform agreement on the test support controls the difference of the two statistics. -/
theorem weightedStatistic_sub_tendsto_zero (f : C_c(ℝ, ℝ)) {r s : ℕ → ℝ → ℝ}
    (hr : ∀ X, AEStronglyMeasurable (r X) volume)
    (hs : ∀ᶠ X in atTop, Continuous (s X))
    (h : ∀ ε > 0, ∀ᶠ X in atTop, ∀ t ∈ tsupport (f : ℝ → ℝ), |r X t - s X t| ≤ ε) :
    Tendsto (fun X => weightedStatistic (r X) f - weightedStatistic (s X) f) atTop (𝓝 0) := by
  let M := ∫ t : ℝ, ‖f t‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hf : Integrable (fun t : ℝ => ‖f t‖) volume := (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport (μ := volume)).norm
  have bound {X : ℕ} {δ : ℝ} (hX : ∀ t ∈ tsupport (f : ℝ → ℝ), |r X t - s X t| ≤ δ) :
      ∀ᵐ t : ℝ ∂volume, ‖f t * (r X t - s X t)‖ ≤ ‖f t‖ * δ := by
    filter_upwards with t
    by_cases ht : f t = 0
    · simp [ht]
    · simpa only [norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (hX t (subset_tsupport _ ht)) (abs_nonneg (f t))
  have lim : Tendsto (fun X => ∫ t, f t * (r X t - s X t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (M + 1)
    have hd : 0 < M + 1 := by linarith
    filter_upwards [h δ (div_pos hε hd)] with X hX
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t : ℝ, ‖f t‖ * δ := norm_integral_le_of_norm_le (hf.mul_const δ) (bound hX)
      _ = M * δ := integral_mul_const δ _
      _ < ε := by
        rw [show M * δ = (M * ε) / (M+1) by simp [δ, mul_div_assoc], div_lt_iff₀ hd]
        linarith
  have lim' := lim.const_mul Real.pi⁻¹
  rw [mul_zero] at lim'
  apply lim'.congr'
  filter_upwards [hs, h 1 zero_lt_one] with X hc hX
  have hdiff : Integrable (fun t => f t * (r X t - s X t)) volume := by
    apply hf.mono' (f.continuous.aestronglyMeasurable.mul ((hr X).sub hc.aestronglyMeasurable))
    change ∀ᵐ t : ℝ ∂volume, ‖f t * (r X t - s X t)‖ ≤ ‖f t‖
    simpa only [mul_one] using bound hX
  have hsI : Integrable (fun t => f t * s X t) volume := (f.continuous.mul hc).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right (μ := volume)
  have hrI : Integrable (fun t => f t * r X t) volume := by
    simpa only [Pi.add_def, mul_sub, sub_add_cancel] using hdiff.add hsI
  simp only [weightedStatistic, mul_sub, integral_sub hrI hsI]

end AHVR.PrimeReconstruction
