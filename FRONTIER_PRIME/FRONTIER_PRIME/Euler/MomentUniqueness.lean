import FRONTIER_PRIME.Euler.MomentLaw
import Mathlib.Probability.Moments.ComplexMGF

/-! A measure with exponential moments on [2,∞) is determined by their values.
The density exp(3t) gives a finite measure whose characteristic function is
the original complex moment-generating function on the line Re z = 3. -/

namespace FrontierPrime.Expanded
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false

private theorem ray_analytic {μ : Measure ℝ}
    (hi : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) μ) :
    AnalyticOnNhd ℂ (complexMGF id μ) {z : ℂ | 2 < z.re} := by
  intro z hz
  change 2 < z.re at hz
  apply analyticAt_complexMGF
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (Ioi_mem_nhds hz) ?_
  intro x hx
  exact hi x (le_of_lt hx)

private theorem ray_agreement {μ ν : Measure ℝ}
    (hi : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) μ)
    (hj : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) ν)
    (he : ∀ x : ℝ, 2 ≤ x →
      (∫ t : ℝ, Real.exp (x * t) ∂μ) = ∫ t : ℝ, Real.exp (x * t) ∂ν) :
    Set.EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | 2 < z.re} := by
  have h3 : ((3 : ℝ) : ℂ) ∈ {z : ℂ | 2 < z.re} := by
    change (2 : ℝ) < ((3 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    norm_num
  refine (ray_analytic hi).eqOn_of_preconnected_of_mem_closure (ray_analytic hj)
    ((convex_Ioi (𝕜 := ℝ) (2 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected h3 ?_
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let x : ℝ := 3 + ε / 2
  have hx : 3 < x := by dsimp [x]; linarith
  have hne : (x : ℂ) ≠ ((3 : ℝ) : ℂ) := fun h => hx.ne' (Complex.ofReal_injective h)
  have hm : mgf id μ x = mgf id ν x := he x (by linarith only [hx])
  have hc : complexMGF id μ x = complexMGF id ν x := by
    rw [complexMGF_ofReal, complexMGF_ofReal, hm]
  refine ⟨(x : ℂ), ⟨hc, hne⟩, ?_⟩
  rw [Complex.isometry_ofReal.dist_eq, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
  dsimp [x]
  linarith

private noncomputable def rayDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (3 * t))

private theorem ray_measurable : Measurable rayDensity := by unfold rayDensity; fun_prop

private theorem ray_finite {μ : Measure ℝ}
    (h : Integrable (fun t : ℝ => Real.exp (3 * t)) μ) :
    IsFiniteMeasure (μ.withDensity rayDensity) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (Eventually.of_forall fun t => (Real.exp_pos (3 * t)).le)).mpr h

private theorem ray_charFun (μ : Measure ℝ) (s : ℝ) :
    charFun (μ.withDensity rayDensity) s =
      complexMGF id μ (3 + (s : ℂ) * Complex.I) := by
  have hfin : ∀ᵐ t ∂μ, rayDensity t < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← complexMGF_id_mul_I]
  unfold complexMGF
  rw [integral_withDensity_eq_integral_toReal_smul ray_measurable hfin]
  apply integral_congr_ae
  filter_upwards with t
  change (rayDensity t).toReal • Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)) =
    Complex.exp ((3 + (s : ℂ) * Complex.I) * (t : ℂ))
  rw [rayDensity, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add]

private theorem ray_recover (μ : Measure ℝ) :
    (μ.withDensity rayDensity).withDensity (fun t => (rayDensity t)⁻¹) = μ := by
  refine withDensity_inv_same ray_measurable ?_ ?_
  · exact Eventually.of_forall fun t => (ENNReal.ofReal_pos.mpr (Real.exp_pos (3 * t))).ne'
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_ne_top

theorem moment_unique {μ ν : Measure ℝ}
    (hi : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) μ)
    (hj : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) ν)
    (he : ∀ x : ℝ, 2 ≤ x →
      (∫ t : ℝ, Real.exp (x * t) ∂μ) = ∫ t : ℝ, Real.exp (x * t) ∂ν) :
    μ = ν := by
  letI : IsFiniteMeasure (μ.withDensity rayDensity) := ray_finite (hi 3 (by norm_num))
  letI : IsFiniteMeasure (ν.withDensity rayDensity) := ray_finite (hj 3 (by norm_num))
  have htilt : μ.withDensity rayDensity = ν.withDensity rayDensity := by
    refine Measure.ext_of_charFun (funext fun s => ?_)
    rw [ray_charFun, ray_charFun]
    have hs : (3 + (s : ℂ) * Complex.I) ∈ {z : ℂ | 2 < z.re} := by
      change 2 < (3 + (s : ℂ) * Complex.I).re
      rw [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      norm_num
    exact ray_agreement hi hj he hs
  calc
    μ = (μ.withDensity rayDensity).withDensity (fun t => (rayDensity t)⁻¹) :=
      (ray_recover μ).symm
    _ = (ν.withDensity rayDensity).withDensity (fun t => (rayDensity t)⁻¹) := by rw [htilt]
    _ = ν := ray_recover ν

end FrontierPrime.Expanded
