import Endpoint

/-!
# A uniform reciprocal budget

For r ≥ 1 the reciprocal term lies far below the centers of the Gaussian
windows. A uniform Gaussian estimate, a bound on the largest walk weight,
and elementary exponential estimates leave a positive margin for all four
rows together. This part does not depend on the interpolation table.
-/

noncomputable section

namespace Peng.Cert

open Finset Real MeasureTheory

/-- The first five summands alone contribute more than four times the
largest possible unnormalized walk weight. -/
lemma Row.lam_quarter {w : Row} (hw : w.Regular) (ha : 300 ≤ w.alpha) (j : ℕ) :
    w.lam j ≤ 1/4 := by
  have ha₀ : 0 ≤ w.alpha := by linarith
  have top : w.weight j ≤ w.alpha^2 := by
    unfold Row.weight
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (sub_le_self _ (sq_nonneg _)) ha₀) 2
  have bottom : 4 * w.alpha^2 ≤ w.norm := by
    calc
      _ ≤ ∑ _i ∈ Icc (1:ℕ) 5, (9/10 * w.alpha)^2 := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        norm_num
        linarith only [sq_nonneg w.alpha]
      _ ≤ ∑ i ∈ Icc (1:ℕ) 5, w.weight i := by
        refine sum_le_sum fun i hi => ?_
        have h₅ : (i : ℝ) ≤ 5 := by exact_mod_cast (mem_Icc.mp hi).2
        have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₅ 2
        have h : 9/10 * w.alpha ≤ w.alpha - (i:ℝ)^2 := by linarith only [ha,h₂]
        exact pow_le_pow_left₀ (by positivity) (h.trans (le_max_left _ _)) 2
      _ ≤ w.norm := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => w.weight_nn i)
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by decide)⟩
  apply (div_le_iff₀ (Row.norm_pos hw)).mpr
  linarith only [top,bottom]

lemma Row.B_half {w : Row} (hw : w.Regular) (ha : 300 ≤ w.alpha) :
    w.B ≤ 1/2 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1/2 := by
    calc
      _ ≤ ∑ j ∈ Icc 1 74, w.lam j * (1/2) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Row.lam_nonneg hw j)
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, (Row.lam_quarter hw ha j).trans (by norm_num)⟩
      _ = _ := by rw [← sum_mul, Row.lam_sum hw, one_mul]
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
  rw [Row.B_cube]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2)
    (show 0 ≤ gamma by norm_num [gamma])).trans (by norm_num [gamma])

lemma exp_le_five_thirds {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 5/3 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  rw [sq, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show x+x ≤ 1 by linarith)).trans
    (by linarith only [Real.exp_one_lt_d9])

/-- The factor 1 - log r / ell offsets the exponential tilt within the
window. Beyond the window the triangular kernel vanishes. -/
lemma Row.D_reciprocal {w : Row} (hu : -2 ≤ w.u) {r : ℝ} (hr : 1 ≤ r) :
    w.D (1/r) ≤ 2 := by
  have hx := Real.log_nonneg hr
  unfold Row.D
  rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg hx]
  rcases le_total ell (Real.log r) with h | h
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div ell_pos).mpr h)), zero_mul]
    norm_num
  have h₁ : max (1 - Real.log r / ell) 0 ≤ Real.exp (-(Real.log r / ell)) := by
    refine max_le ?_ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-(Real.log r / ell))]
  have h₂ : (4/3)*Real.log r ≤ Real.log r / ell := by
    apply (le_div_iff₀ ell_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left ell_window.2.le hx, hx]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (exp_le_five_thirds
    (by linarith only [h,ell_window.2,h₂,mul_le_mul_of_nonneg_right hu hx])).trans (by norm_num)

/-- A quadratic in log r controls the tilted factor on the whole half-line. -/
lemma Row.E_reciprocal {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5)
    (ht : -7/5 ≤ w.t) {r : ℝ} (hr : 1 ≤ r) :
    w.E (1/r) ≤ 3 := by
  have hsp := hw.2.2.2.2.2.1
  have hx := Real.log_nonneg hr
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have h₁ : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 9/5 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1, mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have h₂ : (Real.log r)^2 ≤ 3*(Real.log r)^2 / (8*w.s^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs 2)
      (sq_nonneg (Real.log r)), sq_nonneg (Real.log r)]
  have h₃ : w.t * (-Real.log r) - 3*(Real.log r)^2/(8*w.s^2) ≤ 1/2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right ht hx, sq_nonneg (Real.log r - 7/10)]
  unfold Row.E
  rw [one_div, Real.log_inv, neg_sq]
  exact (mul_le_mul h₁ (exp_le_five_thirds h₃) (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num)

/-- For the reverse window the Gaussian decay absorbs the multiplier r.
Even R ≥ 16 allows the same estimate throughout the integration interval. -/
lemma G_reciprocal {R s : ℝ} (hR : 16 ≤ R) (hsp : 0 < s) (hs : s ≤ 3/5)
    {r : ℝ} (hr : 1 ≤ r) :
    r * G s (Real.log ((1/r)/R)) ≤ 1/20000 := by
  have hrp := zero_lt_one.trans_le hr
  have hRp : 0 < R := by linarith
  have hx := Real.log_nonneg hr
  have hl : 4 * ell ≤ Real.log R := by
    have H := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (show (2:ℝ)^4 ≤ R by linarith)
    rw [Real.log_pow] at H
    simpa only [ell, Nat.cast_ofNat] using H
  unfold G
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hq : 2 + Real.log r ≤ -(Real.log ((1/r)/R) + t) := by
        rw [Real.log_div (by positivity) hRp.ne', one_div, Real.log_inv]
        linarith only [hl, ht.2, ell_window.1]
      have hsq : 10 + Real.log r ≤ (Real.log ((1/r)/R) + t)^2 / s^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ 2 + Real.log r) hq 2
        have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs 2)
          (show 0 ≤ 10 + Real.log r by linarith)
        linarith only [h₁,h₂,sq_nonneg (Real.log r),hx]
      calc
        _ = Real.exp (Real.log r + -((Real.log ((1/r)/R) + t)^2/s^2)) := by
          rw [Real.exp_add, Real.exp_log hrp]
        _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hsq])
        _ ≤ _ := exp_neg_ten
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A rational upper bound independent of r. -/
def Row.reciprocalCap (w : Row) : ℝ :=
  w.p * (w.alpha * (1/20000) + (1/2)/3 * (w.z^2 * 2 + 2 * 3 / w.z))

lemma Row.used_reciprocal {w : Row} (hw : w.Regular) (hR : 16 ≤ w.R)
    (ha : 300 ≤ w.alpha) (hs : w.s ≤ 3/5) (hu : -2 ≤ w.u) (ht : -7/5 ≤ w.t)
    {r : ℝ} (hr : 1 ≤ r) : w.used (1/r) ≤ w.reciprocalCap := by
  have hsp := hw.2.2.2.2.2.1
  have hz := hw.2.2.2.2.2.2.2.1
  have hg := G_reciprocal hR hsp hs hr
  have hd := Row.D_reciprocal hu hr
  have he := Row.E_reciprocal hw hs ht hr
  have hD : 0 ≤ w.D (1/r) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hE : 0 ≤ w.E (1/r) :=
    mul_nonneg (div_nonneg (mul_nonneg hsp.le (Real.sqrt_nonneg _)) ell_pos.le)
      (Real.exp_pos _).le
  unfold Row.used Row.reciprocalCap
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  apply add_le_add
  · rw [div_div_eq_mul_div, div_one, mul_assoc, mul_comm _ r]
    exact mul_le_mul (by linarith only [Row.M_le hw]) hg
      (mul_nonneg (zero_le_one.trans hr) (G_nn _ _)) (by linarith only [ha])
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_half hw ha) (by norm_num)
    · exact add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hz.le)

/-- The four reciprocal charges use at most 95 percent of the budget. -/
theorem reciprocal_margin {r : ℝ} (hr : 1 ≤ r) : 1/10 ≤ m (1/r) := by
  have h₁ := Row.used_reciprocal regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [row1]) (by norm_num [row1]) (by norm_num [row1]) hr
  have h₂ := Row.used_reciprocal regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [row2]) (by norm_num [row2]) (by norm_num [row2]) hr
  have h₃ := Row.used_reciprocal regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [row3]) (by norm_num [row3]) (by norm_num [row3]) hr
  have h₄ := Row.used_reciprocal regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4]) (by norm_num [row4]) hr
  have hcap : row1.reciprocalCap + row2.reciprocalCap +
      row3.reciprocalCap + row4.reciprocalCap ≤ 19/20 := by
    norm_num [Row.reciprocalCap, row1, row2, row3, row4]
  unfold m
  linarith only [hcap,h₁,h₂,h₃,h₄]

/-- This is the reciprocal input of the compact scalar reduction. -/
theorem reciprocal_nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ m (1/r) :=
  (by norm_num : (0:ℝ) ≤ 1/10).trans (reciprocal_margin hr)

end Peng.Cert
