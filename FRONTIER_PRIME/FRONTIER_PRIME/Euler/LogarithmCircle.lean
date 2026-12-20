import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-! Control a holomorphic logarithm by the growth of numerator and
denominator on a single circle. Zeros on the circle are allowed. -/
namespace FrontierPrime.Expanded
open Filter Real Metric InnerProductSpace ValueDistribution
set_option autoImplicit false

private theorem proximity_bound {P : ℂ → ℂ} (hd : Differentiable ℂ P)
    {R M : ℝ} (hr : 0 < R) (hm : 0 ≤ M) (hb : ∀ z ∈ sphere (0 : ℂ) R,
      ‖P z‖ ≤ Real.exp M) : proximity P ⊤ R ≤ M := by
  have ha : AnalyticOnNhd ℂ P (sphere (0 : ℂ) |R|) := fun z _ => hd.analyticAt z
  rw [proximity_top]
  refine circleAverage_mono_on_of_le_circle ha.meromorphicOn.circleIntegrable_posLog_norm ?_
  rw [abs_of_pos hr]
  intro z hz
  have h := Real.posLog_le_posLog (norm_nonneg _) (hb z hz)
  simpa only [Real.posLog_apply, Real.log_exp, max_eq_right hm] using h

private theorem proximity_inverse {P : ℂ → ℂ} (hd : Differentiable ℂ P) (h0 : P 0 = 1)
    {R : ℝ} (hr : 0 < R) : proximity P⁻¹ ⊤ R ≤ proximity P ⊤ R := by
  have ha : AnalyticOnNhd ℂ P (closedBall (0 : ℂ) |R|) := fun z _ => hd.analyticAt z
  have hm : Meromorphic P := fun z => (hd.analyticAt z).meromorphicAt
  have hn : P 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  apply sub_nonneg.mp
  change 0 ≤ (proximity P ⊤ - proximity P⁻¹ ⊤) R
  rw [proximity_sub_proximity_inv_eq_circleAverage hm, ha.circleAverage_log_norm hr.ne' hn,
    h0, norm_one, Real.log_one, add_zero]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · refine mul_nonneg (by exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha) u) ?_
    by_cases h : (0 : ℂ) - u = 0
    · simp [h]
    have hb : ‖(0 : ℂ) - u‖ ≤ R := by
      simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hu
    apply Real.log_nonneg
    rw [← div_eq_mul_inv]
    exact (one_le_div (norm_pos_iff.mpr h)).mpr hb
  · simp [hu]

private theorem poisson_bound {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    {R : ℝ} (hr : 0 < R) {w : ℂ} (hw : 2 * ‖w‖ ≤ R) :
    (g w).re ≤ 3 * proximity (fun z => Complex.exp (g z)) ⊤ R := by
  have hw' : w ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  let v := fun z => (g z).re
  let k := Complex.re ∘ herglotzRieszKernel 0 w
  have hv : HarmonicOnNhd v (closedBall 0 R) := fun z _ => (hd.analyticAt z).harmonicAt_re
  have hc : Continuous v := Complex.continuous_re.comp hd.continuous
  have hi : CircleIntegrable (k • v) 0 R :=
    (show CircleIntegrable v 0 R from hc.continuousOn.circleIntegrable').continuousOn_smul
      (Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw'))
  have hh : CircleIntegrable ((3 : ℝ) • (fun z => max 0 (v z))) 0 R :=
    (show Continuous ((3 : ℝ) • (fun z => max 0 (v z))) by fun_prop).continuousOn.circleIntegrable'
  have hb : circleAverage (k • v) 0 R ≤
      circleAverage ((3 : ℝ) • (fun z => max 0 (v z))) 0 R := by
    refine circleAverage_mono hi hh ?_
    rw [abs_of_pos hr]
    intro z hz
    have hu : k z ≤ 3 := by
      refine (re_herglotzRieszKernel_le hz hw').trans ?_
      rw [sub_zero]
      exact (div_le_iff₀ (by linarith : 0 < R - ‖w‖)).mpr (by linarith)
    have hl : 0 ≤ k z := by
      refine le_trans ?_ (le_re_herglotzRieszKernel hz hw')
      rw [sub_zero]
      exact div_nonneg (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 (v z)) hl).trans
      (mul_le_mul_of_nonneg_right hu (le_max_left 0 (v z)))
  rw [show circleAverage (k • v) 0 R = v w from
    hv.circleAverage_re_herglotzRieszKernel_smul hw', circleAverage_smul] at hb
  rw [proximity_top]
  simpa only [Real.posLog_apply, Complex.norm_exp, Real.log_exp, v, smul_eq_mul] using hb

theorem logarithm_circle_bound {Q P g : ℂ → ℂ}
    (hd : Differentiable ℂ Q) (hp : Differentiable ℂ P) (h0 : P 0 = 1)
    (hg : Differentiable ℂ g) (he : ∀ z, Q z = Complex.exp (g z) * P z)
    {R M N : ℝ} (hr : 0 < R) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hq : ∀ z ∈ sphere (0 : ℂ) R, ‖Q z‖ ≤ Real.exp M)
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖P z‖ ≤ Real.exp N)
    {w : ℂ} (hw : 2 * ‖w‖ ≤ R) : (g w).re ≤ 3 * (M + N) := by
  have ha : AnalyticOnNhd ℂ P Set.univ := fun z _ => hp.analyticAt z
  have hnz := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun h => one_ne_zero (h0.symm.trans (h (Set.mem_univ 0))))
  have heq : (fun z => Complex.exp (g z)) =ᶠ[codiscreteWithin Set.univ] Q * P⁻¹ := by
    filter_upwards [hnz] with z hz
    simp only [Pi.mul_apply, Pi.inv_apply, he, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hq' : Meromorphic Q := fun z => (hd.analyticAt z).meromorphicAt
  have hp' : Meromorphic P := fun z => (hp.analyticAt z).meromorphicAt
  refine (poisson_bound hg hr hw).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [proximity_congr_codiscreteWithin (heq.filter_mono
    (codiscreteWithin_mono (Set.subset_univ _))) hr.ne']
  exact (proximity_mul_top_le hq' hp'.inv R).trans
    (add_le_add (proximity_bound hd hr hm hq)
      ((proximity_inverse hp h0 hr).trans (proximity_bound hp hr hn hb)))

end FrontierPrime.Expanded
