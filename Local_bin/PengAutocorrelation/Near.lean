import Endpoint

/-!
# The short interval next to one

Only the first three tabulated numerators can enter the interpolation.
A coarse common bound on the Gaussian contributions suffices here.
-/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

private lemma first_three {i : ℕ} (hi : i ≤ 2) :
    (Peng.Table.ordinate i : ℝ) ≤ 350000000000 := by
  have hn : Peng.Table.ordinate i ≤ 350000000000 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> subst i <;> decide +kernel
  exact_mod_cast hn

lemma interp_near {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) :
    interp r ≤ 7/20 := by
  have ha : address r = 1200*(r-1) := if_pos (by linarith : r < 2)
  have hi : ⌊address r⌋₊ ≤ 1 := by
    have hc := Nat.floor_le (show 0 ≤ address r by rw [ha]; linarith)
    have hlt : (⌊address r⌋₊ : ℝ) < 2 := by linarith only [hc, ha, hu]
    have hn : ⌊address r⌋₊ < 2 := by exact_mod_cast hlt
    omega
  have hmix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ((1-t)*(Peng.Table.ordinate ⌊address r⌋₊ : ℝ) +
        t*(Peng.Table.ordinate (⌊address r⌋₊ + 1) : ℝ)) / 10^12 ≤ 7/20 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (first_three (i := ⌊address r⌋₊) (by omega)) (sub_nonneg.mpr ht')
    have h₂ := mul_le_mul_of_nonneg_left
      (first_three (i := ⌊address r⌋₊ + 1) (by omega)) ht
    linarith only [h₁, h₂]
  rw [interp, if_neg (by linarith : ¬640 ≤ r)]
  exact hmix _ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

private lemma Row.B_near {w : Row} (hw : w.Regular) : w.B ≤ 7/10 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1 := by
    rw [← Row.lam_sum hw]
    refine sum_le_sum fun j hj => mul_le_of_le_one_right (Row.lam_nonneg hw _) ?_
    apply Real.sqrt_le_one.mpr
    rw [← Row.lam_sum hw]
    exact single_le_sum (fun i _ => Row.lam_nonneg hw i) hj
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
  rw [Row.B_cube]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2)
    (show 0 ≤ gamma by norm_num [gamma])) ?_
  norm_num [gamma]

private lemma G_near {R s r : ℝ} (hR : 16 ≤ R) (hs : 0 < s) (hs' : s ≤ 3/5)
    (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) :
    G s (Real.log (r/R)) ≤ 1/20000 := by
  have hr₀ : 0 < r := by linarith
  have hR₀ : 0 < R := by linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 16) hR
  rw [show (16:ℝ) = 2^(4:ℕ) by norm_num, Real.log_pow] at hl
  have hel := ell_window.1
  unfold ell at hel
  norm_num at hl
  unfold G
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hh : 2 ≤ -(Real.log (r/R) + t) := by
        rw [Real.log_div hr₀.ne' hR₀.ne']
        linarith only [hl, hel, Real.log_le_sub_one_of_pos hr₀, hu, ht.2, ell_window.2]
      apply le_trans _ exp_neg_ten
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2
      rw [neg_sq] at hsq
      linarith only [hsq, pow_le_pow_left₀ hs.le hs' 2]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma Row.D_near {w : Row} {r : ℝ} (hu : w.u ≤ 0) (hr : 1 ≤ r) :
    w.D r ≤ 1 := by
  have hl := Real.log_nonneg hr
  have h₁ : max (1 - |Real.log r|/ell) 0 ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (abs_nonneg _) ell_pos.le)) zero_le_one
  have h₂ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu hl)
  exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

private lemma Row.E_near {w : Row} {r : ℝ} (hw : w.Regular)
    (hs : w.s ≤ 3/5) (ht : w.t ≤ 0) (hr : 1 ≤ r) : w.E r ≤ 7/4 := by
  have hp := hw.2.2.2.2.2.1
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have ha : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 7/4 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1, mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have he : w.t * Real.log r - 3*(Real.log r)^2 / (8*w.s^2) ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg ht (Real.log_nonneg hr)).trans (by positivity))
  exact (mul_le_mul ha (Real.exp_le_one_iff.mpr he) (Real.exp_pos _).le
    (by norm_num)).trans_eq (mul_one _)

private def Row.nearCap (w : Row) : ℝ :=
  w.p * (w.alpha*(1/20000) + (7/10)/3 * (w.z^2 + 2*(7/4)/w.z))

private lemma Row.near {w : Row} {r : ℝ} (hw : w.Regular) (hR : 16 ≤ w.R)
    (hs : w.s ≤ 3/5) (ht : w.t ≤ 0) (hu : w.u ≤ 0)
    (hr : 1 ≤ r) (hr' : r ≤ 1 + 1/640) : w.used r ≤ w.nearCap := by
  have hp := hw.2.2.2.2.2.1
  have hz := hw.2.2.2.2.2.2.2.1
  have ha : 0 ≤ w.alpha := by linarith only [hw.2.2.2.1]
  have hg := G_near hR hp hs hr hr'
  have he := Row.E_near hw hs ht hr
  have hd := Row.D_near hu hr
  have hn : 0 ≤ w.D r := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hE : 0 ≤ w.E r := mul_nonneg
    (div_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _)) ell_pos.le) (Real.exp_pos _).le
  unfold Row.used Row.nearCap
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  apply add_le_add
  · have hb := mul_le_mul (show w.M-1 ≤ w.alpha by linarith only [Row.M_le hw])
      hg (G_nn _ _) ha
    exact (div_le_iff₀ (by linarith : 0 < r)).mpr
      (hb.trans (le_mul_of_one_le_right (by positivity) hr))
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_near hw) (by norm_num)
    · exact add_le_add (mul_le_of_le_one_right (sq_nonneg _) hd)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hz.le)

/-- Direct bound for the short interval omitted by the reciprocal grid. -/
theorem interp_le_m_near (r : ℝ) (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) : interp r ≤ m r := by
  have h₁ := Row.near regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [row1]) (by norm_num [row1]) hr hu
  have h₂ := Row.near regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [row2]) (by norm_num [row2]) hr hu
  have h₃ := Row.near regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [row3]) (by norm_num [row3]) hr hu
  have h₄ := Row.near regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4]) hr hu
  have hc : row1.nearCap + row2.nearCap + row3.nearCap + row4.nearCap ≤ 4/5 := by
    norm_num [Row.nearCap, row1, row2, row3, row4]
  unfold m
  linarith only [interp_near hr hu, hc, h₁, h₂, h₃, h₄]

end Peng.Cert
