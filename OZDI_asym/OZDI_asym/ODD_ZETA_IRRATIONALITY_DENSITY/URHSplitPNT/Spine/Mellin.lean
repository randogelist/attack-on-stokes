import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Boundary
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.main

/-!
# A variable exponent for the project prefix and sampled Mellin identity

The initial point is always t = 4. We use absolute convergence at 3,
which every Polar.error already supplies. The continuation of the
negative part only has to reach Re t > a + 1. Adapted from
URHWX06Split, URHWX06PrefixSum and URHWX06PrefixGerm.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHCayleyGeometry LanglandsAssembly.GrandRHTaylorObstruction
open WX06 SelectedRealization
open scoped Topology ComplexConjugate

variable {E : ℕ → ℂ} {F A : ℂ → ℂ}

/-- Only the negative part of the mean has to be controlled. -/
def MeanLower (E : ℕ → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, -(C * (N : ℝ)^a) ≤ prefixAverage E N

theorem minus_bound {a : ℝ} (ha : 0 < a) (h : MeanLower E a) :
    LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((a+1+1 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  obtain ⟨C, hC, hc⟩ := h
  apply LSeriesSummable_of_isBigO_rpow (x := a+1+1)
  · rw [Complex.ofReal_re]
    exact hy
  rw [add_sub_cancel_right, Asymptotics.isBigO_iff]
  refine ⟨2*C * (2:ℝ)^(a+1), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hc, eventually_ge_atTop 1]
    with n hn hn1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
  have low : -(C * (↑(n+1 : ℕ) : ℝ)^a) * ↑(n+1 : ℕ) ≤ prefixReal E (n+1) :=
    (le_div_iff₀ hp).mp hn
  rw [prefixMinus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(a+1))]
  calc
    _ ≤ 2*C * (↑(n+1 : ℕ) : ℝ)^(a+1) := by
      refine max_le ?_ (by positivity)
      rw [prefixMass, Real.rpow_add hp, Real.rpow_one]
      linarith only [low]
    _ ≤ 2*C * (2*(n:ℝ))^(a+1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow hp.le (by push_cast; linarith) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]
      ring

section Series

variable {x : ℝ} {t : ℂ}

private theorem prefix_boundary (hx : 0 < x) (h : LSeriesSummable E x)
    (ht : x < t.re) :
    Tendsto (LSeries.term (prefixPlus E - prefixMinus E) t) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := prefix_growth hx h
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ)^(-(t.re - x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp hn).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  rw [LSeries.norm_term_eq, if_neg hn'.ne', prefix_split, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ C * (n : ℝ)^x / (n : ℝ)^t.re :=
      div_le_div_of_nonneg_right (hc n hn'.ne') (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [neg_sub, Real.rpow_sub hp, mul_div_assoc]

private theorem prefix_twice_summable (h : LSeriesSummable E x) (ht : x < t.re) :
    Summable (LSeries.term (twiceReal E) t) := by
  have he : Summable (LSeries.term E t) :=
    LSeriesSummable.of_re_le_re (s := (x : ℂ)) (s' := t) ht.le h
  apply Summable.of_norm
  refine (he.norm.mul_left 2).of_nonneg_of_le (fun n => norm_nonneg _) ?_
  intro n
  change ‖LSeries.term (twiceReal E) t n‖ ≤ 2 * ‖LSeries.term E t n‖
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.norm_term_eq, if_neg hn, LSeries.norm_term_eq, if_neg hn, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [twiceReal, two_mul]
  simpa only [Complex.norm_conj] using norm_add_le (E n) (conj (E n))

private theorem window_sum (hx : 3/2 < x) (h : LSeriesSummable E x) (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((x+1 : ℝ) : EReal))
    (ht : x < t.re) :
    LSeries (twiceReal E) t =
      abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht0 := hx0.trans ht
  have hp := (abel_at (prefixPlus_zero E) (prefixPlus_abscissa hx0 h)
    ht0 (by linarith only [ht])).1
  have hm := (abel_at (prefixMinus_zero E) hl
    ht0 (by linarith only [hx, ht])).1
  have h0 : (prefixPlus E - prefixMinus E) 0 = 0 := by
    rw [Pi.sub_apply, prefixPlus_zero, prefixMinus_zero, sub_zero]
  have hab : HasSum (fun n => abelTerm (prefixPlus E - prefixMinus E) n t)
      (abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t) := by
    have he : (fun n => abelTerm (prefixPlus E - prefixMinus E) n t) =
        fun n => abelTerm (prefixPlus E) n t - abelTerm (prefixMinus E) n t := by
      funext n
      simp only [abelTerm, Pi.sub_apply, sub_mul]
    rw [he]
    exact hp.hasSum.sub hm.hasSum
  have hleft : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, abelTerm (prefixPlus E - prefixMinus E) n t) +
        LSeries.term (prefixPlus E - prefixMinus E) t N)
      atTop (𝓝 ((abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t) + 0)) :=
    hab.tendsto_sum_nat.add (prefix_boundary hx0 h ht)
  rw [add_zero] at hleft
  simp_rw [abelTransform_finite h0 (prefix_step E) t] at hleft
  have hright : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1), LSeries.term (twiceReal E) t n)
      atTop (𝓝 (LSeries (twiceReal E) t)) :=
    (prefix_twice_summable h ht).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hright hleft

end Series

private theorem correction {c : ℝ} (hc0 : 3/2 ≤ c) (ha : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((c+1 : ℝ) : EReal)) :
    AnalyticOnNhd ℂ (prefixCorrection A E) (rightOf c) := by
  have hc : AnalyticOnNhd ℂ prefixChart (rightOf (3/2)) := fun _ hz => chart_analytic hz
  intro t ht
  change c < t.re at ht
  have hw : 3/2 < t.re := hc0.trans_lt ht
  have hn := (abel_at (t := t) (prefixMinus_zero E) hl
    (by linarith) (by linarith)).2
  have hd : AnalyticAt ℂ (fun z : ℂ => z-1) t :=
    analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))
  exact ((((ha.add (reflected_analytic ha)) _ (chart_disk hw)).comp (f := prefixChart)
    (chart_analytic hw)).mul (hc.deriv t hw)).add (hd.mul hn)

private theorem window_germ {x : ℝ} (hx : 3/2 < x) (hx4 : x < 4)
    (hs : LSeriesSummable E x)
    (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((x+1 : ℝ) : EReal))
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
  rw [he, eq, window_sum hx hs hl ht, show primeCayley w = t-1 from chart_inverse hr] at prod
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

/-- The real loss is local to this field or completed object. -/
theorem polar_nonzero {Z : ℂ → Prop} {B : GrandReadout.Completed Z}
    (p : Polar B) {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1)
    (low : MeanLower p.error a) {s : ℂ} (hs : a < s.re) : B.value s ≠ 0 := by
  let F := B.value ∘ primeCayley
  have hf : AnalyticOnNhd ℂ F (Metric.ball 0 1) := analytic_disk B
  have h0 : F 0 ≠ 0 := by simpa [F, primeCayley] using B.at_three
  have hh : AnalyticOnNhd ℂ (prefixProduct F) (rightOf (3/2)) := by
    intro t ht
    change 3/2 < t.re at ht
    exact ((hf.mul (reflected_analytic hf)) _ (chart_disk ht)).comp
      (f := prefixChart) (chart_analytic ht)
  have h4 : prefixProduct F 4 ≠ 0 := by
    simp [prefixProduct, chart_center, reflected, h0]
  have h3 : LSeriesSummable p.error ((3 : ℝ) : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (p.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  have hu := (prefixPlus_abscissa (by norm_num : (0:ℝ) < 3) h3).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (3:ℝ)+1 < 5))
  have hl := minus_bound (by linarith : 0 < a) low
  have hl3 := hl.trans (EReal.coe_le_coe_iff.mpr (by linarith : a+1+1 ≤ (3:ℝ)+1))
  obtain ⟨A, hA, hg⟩ := p.mellin
  have hc : (3:ℝ)/2 ≤ a+1 := by linarith
  have hn := shifted_nonzero hc (by linarith) hh (correction hc hA hl)
    h4 (prefixPlus_zero p.error) (prefixPlus_nonneg p.error) hu
    (window_germ (by norm_num : (3:ℝ)/2 < 3) (by norm_num) h3 hl3 hf hg)
  have ht : s + 1 ∈ rightOf (a+1) := by
    change a + 1 < (s+1).re
    rw [Complex.add_re, Complex.one_re]
    linarith
  intro hz
  apply hn (s+1) ht
  have hi := chart_inverse (t := s+1) (hc.trans_lt ht)
  rw [add_sub_cancel_right] at hi
  simp only [prefixProduct, Function.comp_apply, Pi.mul_apply, F, hi, hz, zero_mul]

end Secondgen.Admission.OddURH.SplitPNT

end
