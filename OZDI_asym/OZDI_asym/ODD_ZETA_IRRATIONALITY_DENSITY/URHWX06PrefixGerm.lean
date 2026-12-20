import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Chart
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Boundary
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PrefixSum

/-!
# WX-06. Pull the actual sampled identity back to the shifted half-plane

No growth of the correction samples is assumed. The only place needing
initial convergence is after the homogeneous equation has been excluded.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open LanglandsAssembly.GrandRHTaylorObstruction
open scoped ComplexConjugate

variable {E : ℕ → ℂ} {F A : ℂ → ℂ}

private theorem initial_or_homogeneous
    (germ : deriv F =ᶠ[𝓝 (0:ℂ)] F * mellinSlope E A) :
    (∃ x : ℝ, 3/2 < x ∧ x < 4 ∧ LSeriesSummable E x) ∨
      ∃ᶠ w in 𝓝[≠] (0:ℂ), deriv F w = (F * A) w := by
  by_cases h : ∃ᶠ w in 𝓝[≠] (0:ℂ), deriv F w = (F * A) w
  · exact Or.inr h
  left
  have hn : ∀ᶠ w in 𝓝[≠] (0:ℂ), deriv F w ≠ (F * A) w := not_frequently.mp h
  have hnear : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → LSeriesSummable E (primeCayley w + 1) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hn, germ] with w hne he
    intro hw
    by_contra hs
    apply hne hw
    simpa only [Pi.mul_apply, mellinSlope, sampledMellin,
      LSeries.eq_zero_of_not_LSeriesSummable _ _ hs, mul_zero, sub_zero] using he
  have hc : Tendsto (fun x : ℝ => prefixChart x) (𝓝[<] 4) (𝓝 0) := by
    have hc4 : 3/2 < (4:ℂ).re := by norm_num
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 4) (𝓝 (4:ℂ)) := by
      simpa using ((Complex.continuous_ofReal.continuousAt (x := (4:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 4)))
    rw [← chart_center]
    exact (chart_analytic hc4).continuousAt.tendsto.comp ht
  have hi : ∀ᶠ x : ℝ in 𝓝[<] 4, 3/2 < x :=
    (show ∀ᶠ x : ℝ in 𝓝 4, 3/2 < x from Ioi_mem_nhds (by norm_num : (3:ℝ)/2 < 4)).filter_mono
      nhdsWithin_le_nhds
  have hj : ∀ᶠ x : ℝ in 𝓝[<] 4, x < 4 := self_mem_nhdsWithin
  obtain ⟨x, hsum, hx, hx'⟩ := ((hc.eventually hnear).and (hi.and hj)).exists
  have he : primeCayley (prefixChart x) + 1 = x := by
    rw [chart_inverse (t := (x:ℂ)) hx, sub_add_cancel]
  have hw : prefixChart x ≠ 0 := by
    intro hz
    rw [hz] at he
    have hr := congrArg Complex.re he
    norm_num [primeCayley] at hr
    linarith
  have hs := hsum hw
  rw [he] at hs
  exact ⟨x, hx, hx', hs⟩

def prefixProduct (F : ℂ → ℂ) := (F * reflected F) ∘ prefixChart

def prefixCorrection (A : ℂ → ℂ) (E : ℕ → ℂ) (t : ℂ) :=
  (A + reflected A) (prefixChart t) * deriv prefixChart t +
    (t-1) * abelTransform (prefixMinus E) t

theorem prefixCorrection_analytic (ha : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal)) :
    AnalyticOnNhd ℂ (prefixCorrection A E) (rightOf (3/2)) := by
  have hc : AnalyticOnNhd ℂ prefixChart (rightOf (3/2)) := fun _ hz => chart_analytic hz
  intro t ht
  change 3/2 < t.re at ht
  have hn := (abel_at (t := t) (prefixMinus_zero E) hl
    (by linarith) (by linarith)).2
  have hd : AnalyticAt ℂ (fun z : ℂ => z-1) t :=
    analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))
  exact ((((ha.add (reflected_analytic ha)) _ (chart_disk ht)).comp (f := prefixChart)
    (chart_analytic ht)).mul (hc.deriv t ht)).add (hd.mul hn)

theorem prefix_germ {x : ℝ} (hx : 3/2 < x) (hx4 : x < 4)
    (hs : LSeriesSummable E x)
    (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal))
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (germ : deriv F =ᶠ[𝓝 (0:ℂ)] F * mellinSlope E A) :
    deriv (prefixProduct F) =ᶠ[𝓝 (4:ℂ)]
      prefixProduct F * positiveSlope (prefixCorrection A E) (prefixPlus E) := by
  have hc : Tendsto prefixChart (𝓝 4) (𝓝 0) := by
    rw [← chart_center]
    exact (chart_analytic (t := 4) (by norm_num)).continuousAt.tendsto
  have hi : (4:ℂ) ∈ rightOf x := by
    change x < (4:ℂ).re
    rw [show (4:ℂ).re = 4 by norm_num]
    exact hx4
  filter_upwards [hc.eventually germ, hc.eventually (reflect_tendsto_zero.eventually germ),
    (rightOpen x).mem_nhds hi] with t h h' ht
  change x < t.re at ht
  have hr := hx.trans ht
  let w := prefixChart t
  have hw : w ∈ Metric.ball (0:ℂ) 1 := chart_disk hr
  have eq : primeCayley w + 1 = t := by
    rw [show primeCayley w = t-1 from chart_inverse hr, sub_add_cancel]
  have hs' : LSeriesSummable E (primeCayley w + 1) := by
    rw [eq]
    exact hs.of_re_le_re ht.le
  change deriv F w = F w * mellinSlope E A w at h
  change deriv F (conj w) = F (conj w) * mellinSlope E A (conj w) at h'
  have prod := reflected_product_ode hf hw h h'
  have hp : conj (primeCayley (conj w)) = primeCayley w := congrFun reflected_cayley w
  have he : mellinSlope E A w + conj (mellinSlope E A (conj w)) =
      (A + reflected A) w - deriv primeCayley w * primeCayley w *
        LSeries (twiceReal E) (primeCayley w + 1) := by
    simp only [mellinSlope, sampledMellin, twiceReal_LSeries hs', Pi.add_apply, reflected,
      map_sub, map_mul, map_add, map_one, reflected_cayley_deriv hw, hp,
      reflected_argument w]
    ring
  rw [he, eq, prefix_sum hx hs hl ht, show primeCayley w = t-1 from chart_inverse hr] at prod
  have hd := ((hf.mul (reflected_analytic hf)) w hw).differentiableAt.hasDerivAt.comp t
    (chart_analytic hr).differentiableAt.hasDerivAt
  change deriv ((F * reflected F) ∘ prefixChart) t = (F * reflected F) w *
    positiveSlope (prefixCorrection A E) (prefixPlus E) t
  refine hd.deriv.trans ?_
  change deriv (F * reflected F) w * deriv prefixChart t = _
  rw [prod, positiveSlope, prefixCorrection]
  let K := abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t
  calc
    _ = (F * reflected F) w * ((A + reflected A) w * deriv prefixChart t -
          (deriv primeCayley w * deriv prefixChart t) * (t-1) * K) := by
            dsimp only [K]
            ring
    _ = _ := by
      rw [show deriv primeCayley w * deriv prefixChart t = 1 from chart_deriv hr]
      dsimp only [w, K]
      ring

/-- BX-42 at the sampled germ. Neither a two-sided estimate nor an initial
summability assumption appears in the statement. -/
theorem MellinMatch.nonzero_of_minus_abscissa (hm : MellinMatch F E)
    (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal))
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 := by
  obtain ⟨A, ha, germ⟩ := hm
  rcases initial_or_homogeneous germ with ⟨x, hx, hx4, hs⟩ | he
  · have hh : AnalyticOnNhd ℂ (prefixProduct F) (rightOf (3/2)) := by
      intro t ht
      change 3/2 < t.re at ht
      exact ((hf.mul (reflected_analytic hf)) _ (chart_disk ht)).comp (f := prefixChart) (chart_analytic ht)
    have h4 : prefixProduct F 4 ≠ 0 := by
      simp [prefixProduct, chart_center, reflected, h0]
    have hu := (prefixPlus_abscissa (by linarith : 0 < x) hs).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith : x+1 < 5))
    have hn := positive_ode_nonzero hh (prefixCorrection_analytic ha hl) h4
      (prefixPlus_zero E) (prefixPlus_nonneg E) hu (prefix_germ hx hx4 hs hl hf germ)
    intro w hw hz
    have hr : primeCayley w + 1 ∈ rightOf (3/2) := by
      change 3/2 < (primeCayley w + 1).re
      rw [Complex.add_re, Complex.one_re]
      linarith [primeCayley_right hw]
    apply hn _ hr
    simp [prefixProduct, chart_left hw, hz]
  · have ode := hf.deriv.eqOn_of_preconnected_of_frequently_eq (hf.mul ha)
      (convex_ball (0:ℂ) (1:ℝ)).isPreconnected (show (0:ℂ) ∈ Metric.ball 0 1 by simp) he
    intro w hw
    exact analyticODE_zeroFree F A 1 one_pos hf ha h0 ode w
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

#print axioms initial_or_homogeneous

end Secondgen.Admission.OddURH.WX06

end
