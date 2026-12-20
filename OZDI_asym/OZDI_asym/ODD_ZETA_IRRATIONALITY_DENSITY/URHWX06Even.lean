import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Reflect
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06RealSeries
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ProbeImage
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# WX-06. One even reading at the actual sampled interface

The product F F♯ is holomorphic throughout the disk. If the sampled
series fails to converge, its totalized value is zero. The identity
theorem applies to whichever ODE holds frequently near the center.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open LanglandsAssembly.GrandRHTaylorObstruction
open scoped ComplexConjugate

variable {F A G : ℂ → ℂ} {E : ℕ → ℂ}

private theorem nonzero_of_frequent_ode
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0)
    (hg : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    (h : ∃ᶠ w in 𝓝[≠] (0:ℂ), deriv F w = (F * G) w) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 := by
  have ode := hf.deriv.eqOn_of_preconnected_of_frequently_eq (hf.mul hg)
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected (show (0:ℂ) ∈ Metric.ball 0 1 by simp) h
  intro w hw
  exact analyticODE_zeroFree F G 1 one_pos hf hg h0 ode w
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

#print axioms nonzero_of_frequent_ode

theorem reflect_tendsto_zero : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using (Complex.continuous_conj.continuousAt (x := (0:ℂ))).tendsto

theorem reflected_argument (w : ℂ) : conj (primeCayley w) = primeCayley (conj w) := by
  simp [primeCayley, map_div₀, map_ofNat]

theorem reflected_product_ode {w : ℂ} {a b : ℂ}
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hw : w ∈ Metric.ball (0:ℂ) 1)
    (h : deriv F w = F w * a) (hc : deriv F (conj w) = F (conj w) * b) :
    deriv (F * reflected F) w = (F * reflected F) w * (a + conj b) := by
  have hc' : conj w ∈ Metric.ball (0:ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
  rw [deriv_mul (hf _ hw).differentiableAt ((reflected_analytic hf) _ hw).differentiableAt,
    deriv_reflected (hf _ hc').differentiableAt, hc, h, map_mul, Pi.mul_apply]
  unfold reflected
  ring

private theorem real_mellin_slope {w : ℂ} (hw : w ∈ Metric.ball (0:ℂ) 1)
    (h : LSeriesSummable E (primeCayley w + 1)) :
    mellinSlope E A w + conj (mellinSlope E A (conj w)) =
      mellinSlope (twiceReal E) (A + reflected A) w := by
  have hp : conj (primeCayley (conj w)) = primeCayley w := congrFun reflected_cayley w
  simp only [mellinSlope, sampledMellin, twiceReal_LSeries h, Pi.add_apply, reflected,
    map_sub, map_mul, map_add, map_one, reflected_cayley_deriv hw, hp,
    reflected_argument w]
  ring

theorem even_halfBound (h0 : E 0 = 0) (h : Small (evenReading E)) :
    HalfBound (fun n => (E n).re) :=
  halfBound_of_probe probeEven_pos (by simp [h0]) probeVariation.1 h

theorem MellinMatch.nonzero_of_even (hm : MellinMatch F E)
    (he : HalfBound (fun n => (E n).re))
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 := by
  obtain ⟨A, ha, germ⟩ := hm
  let V := F * reflected F
  let D := mellinSlope (twiceReal E) (A + reflected A)
  have hv : AnalyticOnNhd ℂ V (Metric.ball 0 1) := hf.mul (reflected_analytic hf)
  have hv0 : V 0 ≠ 0 := by
    simp [V, reflected, h0]
  have hd : AnalyticOnNhd ℂ D (Metric.ball 0 1) := by
    intro w hw
    exact ((ha w hw).add (reflected_analytic ha w hw)).sub
      (((analytic_cayley_disk.deriv w hw).mul (analytic_cayley_disk w hw)).mul
        ((twiceReal_bound he).analytic w hw))
  have alt : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w = (F * A) w ∨ deriv V w = (V * D) w := by
    filter_upwards [germ, reflect_tendsto_zero.eventually germ,
      Metric.ball_mem_nhds (0:ℂ) one_pos] with w h hc hw
    change deriv F w = F w * mellinSlope E A w at h
    change deriv F (conj w) = F (conj w) * mellinSlope E A (conj w) at hc
    by_cases hs : LSeriesSummable E (primeCayley w + 1)
    · right
      have prod := reflected_product_ode hf hw h hc
      rw [real_mellin_slope hw hs] at prod
      exact prod
    · left
      simpa only [mellinSlope, sampledMellin, LSeries.eq_zero_of_not_LSeriesSummable _ _ hs,
        mul_zero, sub_zero, Pi.mul_apply] using h
  have freq : ∃ᶠ w in 𝓝[≠] (0:ℂ), deriv F w = (F * A) w ∨ deriv V w = (V * D) w :=
    (alt.filter_mono nhdsWithin_le_nhds).frequently
  rcases frequently_or_distrib.mp freq with h | h
  · exact nonzero_of_frequent_ode hf h0 ha h
  · intro w hw hz
    apply nonzero_of_frequent_ode hv hv0 hd h w hw
    simp [V, hz]

end Secondgen.Admission.OddURH.WX06

end
