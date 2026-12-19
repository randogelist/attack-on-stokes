import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGenerating
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReflection
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHStrip
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPeriodize
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPeriodicGrowth
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Uniqueness from the odd rows at one half

A sequence in the kernel of all half-scale odd rows gives a reflection about 1/2.
Bounded alternating binomial differences continue its generating function to an
overlapping strip. Periodicity and quadratic growth then kill the whole kernel.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Set
open scoped Topology

theorem extend_overlap {F : ℂ → ℂ}
    (ha : ∀ z : ℂ, |z.re| < 3/5 → DifferentiableAt ℂ F z)
    (hl : ∀ z : ℂ, ‖z-1/2‖ < 1/10 → F z = F (z-1))
    (z : ℂ) (hz : |z.re| < 3/5) (hz' : |(z-1).re| < 3/5) :
    F z = F (z-1) := by
  let U := {t : ℂ | 2/5 < t.re} ∩ {t : ℂ | t.re < 3/5}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hc : IsPreconnected U :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hf : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro w hw
    exact (ha w (abs_lt.mpr ⟨lt_trans (by norm_num : -(3/5:ℝ) < 2/5)
      hw.1, hw.2⟩)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => F (w-1)) U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro w hw
    have hu : |(w-1).re| < 3/5 := by
      change 2/5 < w.re ∧ w.re < 3/5 at hw
      rw [Complex.sub_re, Complex.one_re, abs_lt]
      constructor <;> linarith
    have hh : DifferentiableAt ℂ (fun t : ℂ => t-1) w :=
      differentiableAt_id.sub (differentiableAt_const _)
    exact ((ha _ hu).comp w (f := fun t : ℂ => t-1) hh).differentiableWithinAt
  have he : F =ᶠ[𝓝 (1/2 : ℂ)] (fun w : ℂ => F (w-1)) := by
    filter_upwards [Metric.ball_mem_nhds (1/2 : ℂ) (by norm_num : (0:ℝ) < 1/10)] with w hw
    exact hl w (by simpa only [Metric.mem_ball, dist_eq_norm] using hw)
  have hfinal := hf.eqOn_of_preconnected_of_eventuallyEq hg hc
    (show (1/2 : ℂ) ∈ U by norm_num [U]) he
  refine hfinal (show z ∈ U from ?_)
  rw [Complex.sub_re, Complex.one_re, abs_lt] at hz'
  exact ⟨by change 2/5 < z.re; linarith, (abs_lt.mp hz).2⟩

private theorem strip_zero {d : ℕ → ℂ} {B : ℝ} (hd : ∀ k, ‖delta d k‖ ≤ B)
    (hl : ∀ z : ℂ, ‖z-1/2‖ < 1/10 → stripSeries d z = stripSeries d (z-1))
    {z : ℂ} (hz : |z.re| < 3/5) : stripSeries d z = 0 := by
  have ha := fun (t : ℂ) (ht : |t.re| < 3/5) => strip_diff hd ht
  obtain ⟨G, hG, hp, he, ht⟩ := periodize_strip ha (extend_overlap ha hl)
  have hB := (norm_nonneg _).trans (hd 0)
  have hc : 0 ≤ 16 * B := by positivity
  have hg (w : ℂ) : ‖G w‖ ≤ 16 * B * (1 + ‖w‖)^2 := by
    obtain ⟨t, hrt, hnt, hw⟩ := ht w
    rw [hw]
    exact (strip_growth hd (hrt.trans_lt (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) hc)
  rw [← he z hz, periodic_polynomial_constant 2 hG hp hc hg z, he 0 (by norm_num)]
  simp [stripSeries]

theorem recover_coefficients {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (hz : ∀ t : ℂ, ‖t‖ < 3/5 → (∑' j : ℕ, d j * t^(2*j+2)) = 0) : d = 0 := by
  have hp := (bounded_power_series hb).hasFPowerSeriesAt
  apply (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ (c := d)).mp
  apply hp.eq_zero_of_eventually
  apply hp.analyticAt.frequently_zero_iff_eventually_zero.mp
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4))] with w hw hw'
  have hn : w ≠ 0 := hw
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < (2:ℕ))
  have ht : ‖t‖ < 3/5 := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow] at hw'
    nlinarith
  have he : (∑' j : ℕ, d j * (t^2)^j) * t^2 = 0 := by
    rw [← tsum_mul_right, ← hz t ht]
    apply tsum_congr
    intro j
    rw [pow_add, pow_mul, mul_assoc]
  exact (mul_eq_zero.mp he).resolve_right hn

theorem half_kernel_zero {d : ℕ → ℂ} {B C : ℝ}
    (hb : ∀ j, ‖d j‖ ≤ B) (hd : ∀ k, ‖delta d k‖ ≤ C)
    (ho : ∀ m : ℕ, HasSum (fun j : ℕ =>
      ((2*j+2).choose (2*m+1) : ℂ) * (1/2:ℂ)^(2*j+2) * d j) 0) : d = 0 := by
  have hl (z : ℂ) (hz : ‖z-1/2‖ < 1/10) : stripSeries d z = stripSeries d (z-1) := by
    have hc : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    have h₁ : ‖(1/2:ℂ)+(z-1/2)‖ < 3/5 :=
      (norm_add_le _ _).trans_lt (by linarith)
    have h₂ : ‖(1/2:ℂ)-(z-1/2)‖ < 3/5 :=
      (norm_sub_le _ _).trans_lt (by linarith)
    have he := half_reflection hb ho hz
    rw [euler_series hd h₁, euler_series hd h₂,
      show (1/2:ℂ)+(z-1/2) = z by ring,
      show (1/2:ℂ)-(z-1/2) = -(z-1) by ring, neg_sq] at he
    exact he
  apply recover_coefficients hb
  intro t ht
  rw [euler_series hd ht]
  exact strip_zero hd hl ((Complex.abs_re_le_norm t).trans_lt ht)

#print axioms half_kernel_zero

end Secondgen.Admission.OddURH

end
