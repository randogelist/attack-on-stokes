import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.BdIntEqZeroOfPrimitive
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Complex MeasureTheory

namespace GlobalTheory.PerronKernel

lemma ne_zero_of_re {σ t : ℝ} (h : σ ≠ 0) : (σ : ℂ) + t * I ≠ 0 := by
  intro h0
  apply h
  simpa using congrArg Complex.re h0

lemma ne_zero_of_im {σ t : ℝ} (h : t ≠ 0) : (σ : ℂ) + t * I ≠ 0 := by
  intro h0
  apply h
  simpa using congrArg Complex.im h0

lemma cont_vinv {σ : ℝ} (h : σ ≠ 0) : Continuous fun t : ℝ => ((σ : ℂ) + t * I)⁻¹ := by
  exact (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + t * I).inv₀ fun t => ne_zero_of_re h

lemma cont_hinv {t : ℝ} (h : t ≠ 0) : Continuous fun σ : ℝ => ((σ : ℂ) + t * I)⁻¹ := by
  exact (by fun_prop : Continuous fun σ : ℝ => (σ : ℂ) + t * I).inv₀ fun σ => ne_zero_of_im h

private lemma integral_arctan_kernel {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (∫ x in a..b, ((s / (x ^ 2 + s ^ 2) : ℝ) : ℂ)) =
      (Real.arctan (b / s) - Real.arctan (a / s) : ℝ) := by
  rw [Complex.ofReal_sub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    apply HasDerivAt.ofReal_comp
    apply ((Real.hasDerivAt_arctan (x/s)).comp x ((hasDerivAt_id' x).div_const s)).congr_deriv
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    apply Complex.continuous_ofReal.comp
    exact continuous_const.div (by fun_prop) (fun x => by positivity)

private lemma inv_pair (u v : ℝ) :
    (((u : ℂ) - v * I)⁻¹ + ((u : ℂ) + v * I)⁻¹ = 2 * (u / (u^2+v^2) : ℝ)) ∧
      (((u : ℂ) - v * I)⁻¹ - ((u : ℂ) + v * I)⁻¹ = 2 * I * (v / (u^2+v^2) : ℝ)) := by
  constructor <;> apply Complex.ext <;>
    simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub, mul_neg, div_eq_mul_inv, add_comm] <;> ring

lemma vinv {σ : ℝ} (h : σ ≠ 0) (T : ℝ) :
    ∫ t in (-T)..T, ((σ : ℂ) + t * I)⁻¹ = ((2 * Real.arctan (T / σ) : ℝ) : ℂ) := by
  let f (t : ℝ) := ((σ : ℂ) + t * I)⁻¹
  have hc : Continuous f := cont_vinv h
  have hn : (∫ t in (-T)..T, f (-t)) = ∫ t in (-T)..T, f t := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hp := intervalIntegral.integral_congr (μ := volume) (a := -T) (b := T) (fun t _ =>
    show f (-t) + f t = 2 * (σ / (t^2+σ^2) : ℝ) by simpa [f, sub_eq_add_neg, add_comm] using (inv_pair σ t).1)
  rw [intervalIntegral.integral_add (show IntervalIntegrable (fun t => f (-t)) volume (-T) T from (hc.comp continuous_neg).intervalIntegrable _ _) (hc.intervalIntegrable _ _), hn,
    intervalIntegral.integral_const_mul, integral_arctan_kernel h, neg_div, Real.arctan_neg] at hp
  change (∫ t in (-T)..T, f t) = _
  push_cast at *
  linear_combination hp / 2

lemma hinv {T : ℝ} (h : T ≠ 0) (a b : ℝ) :
    (∫ x in a..b, ((x : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) - ∫ x in a..b, ((x : ℂ) + T * I)⁻¹
      = 2 * I * ((Real.arctan (b / T) - Real.arctan (a / T) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_sub ((cont_hinv (neg_ne_zero.mpr h)).intervalIntegrable _ _)
    ((cont_hinv h).intervalIntegrable _ _)]
  simp_rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, (inv_pair _ _).2]
  rw [intervalIntegral.integral_const_mul, integral_arctan_kernel h]

lemma norm_exp (L σ t : ℝ) : ‖cexp (L * ((σ : ℂ) + t * I))‖ = Real.exp (L * σ) := by
  rw [Complex.norm_exp]
  simp

lemma vbound (L : ℝ) {σ T : ℝ} (h : σ ≠ 0) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, cexp (L * ((σ : ℂ) + t * I)) / ((σ : ℂ) + t * I)‖
      ≤ Real.exp (L * σ) / |σ| * (2 * T) := by
  have hb : ∀ t ∈ Set.uIoc (-T) T,
      ‖cexp (L * ((σ : ℂ) + t * I)) / ((σ : ℂ) + t * I)‖ ≤ Real.exp (L * σ) / |σ| := by
    intro t _
    rw [norm_div, norm_exp]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr h)
    simpa using Complex.abs_re_le_norm ((σ : ℂ) + t * I)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rwa [show |T - -T| = 2 * T by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]] at this

lemma hbound {L : ℝ} (hL : L ≠ 0) {t a b : ℝ} (h : t ≠ 0) (hab : a ≤ b) :
    ‖∫ x in a..b, cexp (L * ((x : ℂ) + t * I)) / ((x : ℂ) + t * I)‖
      ≤ (Real.exp (L * b) - Real.exp (L * a)) / (L * |t|) := by
  have hb : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioc a b →
      ‖cexp (L * ((x : ℂ) + t * I)) / ((x : ℂ) + t * I)‖ ≤ Real.exp (L * x) / |t| := by
    refine Filter.Eventually.of_forall fun x _ => ?_
    rw [norm_div, norm_exp]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr h)
    simpa using Complex.abs_im_le_norm ((x : ℂ) + t * I)
  calc _ ≤ ∫ x in a..b, Real.exp (L * x) / |t| :=
        intervalIntegral.norm_integral_le_of_norm_le hab hb
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (L * x) / |t|).intervalIntegrable _ _)
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left Real.exp hL, integral_exp]
      simp only [smul_eq_mul]
      ring

lemma rect_right (L : ℝ) {a b : ℝ} (T : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, cexp (L * ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
    - (∫ x in a..b, cexp (L * ((x : ℂ) + T * I)) / ((x : ℂ) + T * I))
    + I * (∫ t in (-T)..T, cexp (L * ((b : ℂ) + t * I)) / ((b : ℂ) + t * I))
    - I * (∫ t in (-T)..T, cexp (L * ((a : ℂ) + t * I)) / ((a : ℂ) + t * I)) = 0 := by
  let f (z : ℂ) := cexp (L * z) / z
  have hd : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
    rintro z ⟨hre, _⟩
    rw [Set.uIcc_of_le hab] at hre
    have hz : z ≠ 0 := fun h => (ha.trans_le hre.1).ne' (congrArg Complex.re h)
    exact ((by fun_prop : Differentiable ℂ (fun z : ℂ => cexp (L * z))).differentiableAt.div
      differentiableAt_id hz).differentiableWithinAt
  simpa only [smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩ hd

lemma rect_left (L : ℝ) {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x in a..b, cexp (L * ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
    - (∫ x in a..b, cexp (L * ((x : ℂ) + T * I)) / ((x : ℂ) + T * I))
    + I * (∫ t in (-T)..T, cexp (L * ((b : ℂ) + t * I)) / ((b : ℂ) + t * I))
    - I * (∫ t in (-T)..T, cexp (L * ((a : ℂ) + t * I)) / ((a : ℂ) + t * I))
      = 2 * Real.pi * I := by
  let f (z : ℂ) := cexp (L * z) / z
  apply (GlobalTheory.ResRect.residue_rectangle f ⟨a, -T⟩ ⟨b, T⟩ {0} (fun _ => 1)
    (lt_trans ha hb) (neg_lt_self hT) ?_ ?_ ?_).trans (by simp)
  · simpa using And.intro ha (And.intro hb (And.intro (neg_lt_zero.mpr hT) hT))
  · intro z hz
    have hz0 : z ≠ 0 := by simpa using hz.2
    exact ((by fun_prop : Differentiable ℂ (fun z : ℂ => cexp (L * z))).differentiableAt.div
      differentiableAt_id hz0).differentiableWithinAt
  · intro p hp
    obtain rfl : p = 0 := by simpa using hp
    let D := dslope (fun z : ℂ => cexp (L * z)) 0
    have hd : DifferentiableOn ℂ D Set.univ :=
      (differentiableOn_dslope Filter.univ_mem).2 (by fun_prop)
    refine ⟨0, D, (differentiableOn_univ.mp hd).analyticAt 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp only [f, D, dslope_of_ne _ hz0, slope_def_field, sub_zero, mul_zero, Complex.exp_zero,
      zero_div, zero_add]
    field_simp
    ring

lemma le_of_forall_large {x B K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (h : ∀ U : ℝ, c ≤ U → x ≤ B + K / U) : x ≤ B := by
  have h0 : Filter.Tendsto (fun U : ℝ => K / U) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlim := h0.const_add B
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim ((Filter.eventually_ge_atTop c).mono fun U hU => h U hU)

lemma norm_le_three {x p q r : ℂ} (h : I * x = p - q + I * r ∨ I * x = q - p + I * r) :
    ‖x‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ := by
  have main (u v : ℂ) : ‖u - v + I * r‖ ≤ ‖u‖ + ‖v‖ + ‖r‖ :=
    (norm_add_le (u-v) (I*r)).trans (add_le_add (norm_sub_le u v) (by simp))
  have hx : ‖I * x‖ = ‖x‖ := by simp
  rw [← hx]
  rcases h with h | h
  · simpa only [h] using main p q
  · simpa only [h, add_comm ‖p‖] using main q p

private lemma norm_rect_right {p q r x : ℂ} (h : p - q + I*r - I*x = 0) :
    ‖x‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ :=
  norm_le_three (Or.inl (by linear_combination -h))

private lemma norm_rect_left {p q r x : ℂ} (h : p - q + I*x - I*r = 2 * Real.pi * I) :
    ‖x - 2*Real.pi‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ :=
  norm_le_three (Or.inr (by linear_combination h))

lemma far_neg {L c T : ℝ} (hL : L < 0) (hc : 0 < c) (hT : 0 < T) :
    ‖∫ t in (-T)..T, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I)‖
      ≤ 2 * Real.exp (L * c) / (T * |L|) := by
  apply le_of_forall_large (c := c) hc (K := 2 * T * Real.exp (L * c)) (by positivity)
  intro U hU
  have hU0 : 0 < U := lt_of_lt_of_le hc hU
  have h3 := norm_rect_right (rect_right L T hc hU)
  have hLT : 0 < T * -L := mul_pos hT (neg_pos.mpr hL)
  have key : ∀ s : ℝ, |s| = T → (Real.exp (L * U) - Real.exp (L * c)) / (L * |s|)
      ≤ Real.exp (L * c) / (T * |L|) := by
    intro s hs
    rw [hs, abs_of_neg hL, show L * T = -(T * -L) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (L * U)]) hLT.le
  have hp := (hbound hL.ne (t := -T) (neg_ne_zero.mpr hT.ne') hU).trans
    (key (-T) (by rw [abs_neg, abs_of_pos hT]))
  have hq := (hbound hL.ne (t := T) hT.ne' hU).trans (key T (abs_of_pos hT))
  have hexp : Real.exp (L * U) ≤ Real.exp (L * c) := Real.exp_le_exp.mpr (by nlinarith)
  have hr : Real.exp (L * U) / |U| * (2 * T) ≤ 2 * T * Real.exp (L * c) / U := by
    rw [abs_of_pos hU0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hU0.le
  have hr' := (vbound L (σ := U) hU0.ne' hT.le).trans hr
  rw [mul_div_assoc (2 : ℝ) (Real.exp (L * c)), two_mul (Real.exp (L * c) / (T * |L|))]
  linarith

lemma far_pos {L c T : ℝ} (hL : 0 < L) (hc : 0 < c) (hT : 0 < T) :
    ‖(∫ t in (-T)..T, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I)) - 2 * Real.pi‖
      ≤ 2 * Real.exp (L * c) / (T * |L|) := by
  apply le_of_forall_large (c := c) hc (K := 2 * T) (by positivity)
  intro U hU
  have hU0 : 0 < U := lt_of_lt_of_le hc hU
  have h3 := norm_rect_left (rect_left L (a := -U) (b := c) (by linarith) hc hT)
  have hLT : 0 < L * T := mul_pos hL hT
  have key : ∀ s : ℝ, |s| = T → (Real.exp (L * c) - Real.exp (L * -U)) / (L * |s|)
      ≤ Real.exp (L * c) / (T * |L|) := by
    intro s hs
    rw [hs, abs_of_pos hL, mul_comm T L]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (L * -U)]) hLT.le
  have hUc : -U ≤ c := by linarith
  have hp := (hbound hL.ne' (t := -T) (neg_ne_zero.mpr hT.ne') hUc).trans
    (key (-T) (by rw [abs_neg, abs_of_pos hT]))
  have hq := (hbound hL.ne' (t := T) hT.ne' hUc).trans (key T (abs_of_pos hT))
  have hexp : Real.exp (L * -U) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : Real.exp (L * -U) / |-U| * (2 * T) ≤ 2 * T / U := by
    rw [abs_neg, abs_of_pos hU0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hU0.le
  have hr' := (vbound L (σ := -U) (by linarith) hT.le).trans hr
  rw [mul_div_assoc (2 : ℝ) (Real.exp (L * c)), two_mul (Real.exp (L * c) / (T * |L|))]
  linarith

lemma near (L : ℝ) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖∫ t in (-T)..T, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I)‖
      ≤ Real.exp (L * c) * (Real.pi + 2 * (T * |L|)) := by
  have hc0 : c ≠ 0 := hc.ne'
  set g : ℝ → ℂ := fun t => (cexp (I * ((L * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I) with hg
  have hpt : ∀ t : ℝ, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I)
      = (Real.exp (L * c) : ℂ) * (g t + ((c : ℂ) + t * I)⁻¹) := by
    intro t
    have hz : (c : ℂ) + t * I ≠ 0 := ne_zero_of_re hc0
    have he : cexp (L * ((c : ℂ) + t * I)) =
        (Real.exp (L * c) : ℂ) * cexp (I * ((L * t : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hg]
    rw [he]
    field_simp
    ring
  have hgc : Continuous g := by
    simp only [hg]
    exact (by fun_prop : Continuous fun t : ℝ => cexp (I * ((L * t : ℝ) : ℂ)) - 1).div
      (by fun_prop) fun t => ne_zero_of_re hc0
  have hgb : ∀ t ∈ Set.uIoc (-T) T, ‖g t‖ ≤ |L| := by
    intro t _
    have hz : (c : ℂ) + t * I ≠ 0 := ne_zero_of_re hc0
    have hzn : 0 < ‖(c : ℂ) + t * I‖ := norm_pos_iff.mpr hz
    simp only [hg]
    rw [norm_div, div_le_iff₀ hzn]
    calc ‖cexp (I * ((L * t : ℝ) : ℂ)) - 1‖ ≤ ‖L * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |L| * |t| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |L| * ‖(c : ℂ) + t * I‖ := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
        simpa using Complex.abs_im_le_norm ((c : ℂ) + t * I)
  have hint : (∫ t in (-T)..T, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I))
      = (Real.exp (L * c) : ℂ) *
        ((∫ t in (-T)..T, g t) + ∫ t in (-T)..T, ((c : ℂ) + t * I)⁻¹) := by
    rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
        ((cont_vinv hc0).intervalIntegrable _ _)]
  rw [hint, vinv hc0 T, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hg2 := intervalIntegral.norm_integral_le_of_norm_le_const hgb
  rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]] at hg2
  have hat : |2 * Real.arctan (T / c)| ≤ Real.pi := by
    rw [abs_of_pos (by have := Real.arctan_pos.mpr (div_pos hT hc); linarith)]
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  calc ‖(∫ t in (-T)..T, g t) + ((2 * Real.arctan (T / c) : ℝ) : ℂ)‖
      ≤ ‖∫ t in (-T)..T, g t‖ + ‖((2 * Real.arctan (T / c) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ |L| * (2 * T) + Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
    _ = Real.pi + 2 * (T * |L|) := by ring

theorem truncated_perron_kernel : ∃ C : ℝ, 0 < C ∧ ∀ y c T : ℝ, 0 < y → y ≠ 1 → 0 < c → 1 ≤ T → ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) - (if 1 < y then 1 else 0)‖ ≤ C * y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  let B : ℝ := 1 / (2 * Real.pi)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max (B * (Real.pi + 2) + 1) (2 * B), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun y c T hy hy1 hc hT => ?_⟩
  have hint : (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))
      = ∫ t in (-T)..T, cexp ((Real.log y : ℝ) * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]
  rw [hint, Real.rpow_def_of_pos hy]
  set L := Real.log y with hLdef
  set V := ∫ t in (-T)..T, cexp (L * ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) with hV
  have hL : L ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hT0 : 0 < T := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE : 0 < Real.exp (L * c) := Real.exp_pos _
  have hLa : 0 < |L| := abs_pos.mpr hL
  have hTL : 0 < T * |L| := mul_pos hT0 hLa
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hfar : ‖(1 / (2 * Real.pi) : ℂ) * V - (if 1 < y then 1 else 0)‖
      ≤ 1 / (2 * Real.pi) * (2 * Real.exp (L * c) / (T * |L|)) := by
    split_ifs with h1
    · have hLp : 0 < L := Real.log_pos h1
      have e : (1 / (2 * Real.pi) : ℂ) * V - 1 = (1 / (2 * Real.pi) : ℂ) * (V - 2 * Real.pi) := by
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        field_simp
      rw [e, norm_mul, hn]
      exact mul_le_mul_of_nonneg_left (far_pos hLp hc hT0) (by positivity)
    · have hLn : L < 0 := Real.log_neg hy (lt_of_le_of_ne (not_lt.mp h1) hy1)
      rw [sub_zero, norm_mul, hn]
      exact mul_le_mul_of_nonneg_left (far_neg hLn hc hT0) (by positivity)
  have hind : ‖(if 1 < y then (1 : ℂ) else 0)‖ ≤ Real.exp (L * c) := by
    split_ifs with h1
    · rw [norm_one]
      exact Real.one_le_exp (mul_nonneg (Real.log_pos h1).le hc.le)
    · rw [norm_zero]
      exact hE.le
  have hnr : ‖(1 / (2 * Real.pi) : ℂ) * V - (if 1 < y then 1 else 0)‖
      ≤ 1 / (2 * Real.pi) * (Real.exp (L * c) * (Real.pi + 2 * (T * |L|))) + Real.exp (L * c) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn]
    exact add_le_add (mul_le_mul_of_nonneg_left (near L hc hT0) (by positivity)) hind
  rcases le_or_gt (T * |L|) 1 with hs | hs
  · rw [min_eq_left (by rw [le_div_iff₀ hTL]; linarith)]
    refine hnr.trans ?_
    calc _ ≤ B * (Real.exp (L*c) * (Real.pi + 2)) + Real.exp (L*c) := by
            dsimp [B]; gcongr; linarith
      _ = (B * (Real.pi + 2) + 1) * Real.exp (L*c) := by ring
      _ ≤ _ := by rw [mul_one]; gcongr; exact le_max_left _ _
  · rw [min_eq_right (by rw [div_le_iff₀ hTL]; linarith)]
    refine hfar.trans ?_
    calc _ = (2 * B) * Real.exp (L*c) * (1 / (T * |L|)) := by dsimp [B]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end GlobalTheory.PerronKernel
