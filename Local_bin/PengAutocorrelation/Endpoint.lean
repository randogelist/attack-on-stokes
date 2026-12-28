import Coverage
import Mathlib.Analysis.Real.Pi.Bounds

/-! The numerical endpoint at 640 by explicit rational estimates. -/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

lemma Row.M_le {w : Row} (hw : w.Regular) : w.M ≤ w.alpha := by
  calc
    w.M ≤ ∑ j ∈ Icc (1:ℕ) 74, w.alpha*w.lam j := by
      refine sum_le_sum fun j hj => ?_
      rcases le_total ((j:ℝ)^2) w.alpha with h|h
      · exact mul_le_mul_of_nonneg_right h (Row.lam_nonneg hw _)
      · simp [Row.lam, Row.weight, max_eq_right (sub_nonpos.mpr h)]
    _ = _ := by rw [← mul_sum, Row.lam_sum hw, mul_one]

lemma Row.B_le {w : Row} (hw : w.Regular) : w.B ≤ 1 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1 := by
    rw [← Row.lam_sum hw]
    refine sum_le_sum fun j hj => mul_le_of_le_one_right (Row.lam_nonneg hw _) ?_
    apply Real.sqrt_le_one.mpr
    rw [← Row.lam_sum hw]
    exact single_le_sum (fun i _ => Row.lam_nonneg hw i) hj
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  have hg : gamma ≤ 1 := by norm_num [gamma]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one
  rw [Row.B_cube, one_pow]
  simpa only [one_pow, one_mul] using
    mul_le_mul hg (pow_le_pow_left₀ hn hs 2) (sq_nonneg _) zero_le_one

lemma log_lower (k : ℕ) {R : ℝ} (hR : 0 < R) :
    (k:ℝ)*(69/100)+1-2^k*R/640 ≤ Real.log (640/R) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^k * R / 640 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) hR.ne', Real.log_pow] at h
  rw [Real.log_div (by norm_num) hR.ne']
  have hi := mul_le_mul_of_nonneg_left ell_window.1.le (Nat.cast_nonneg (α := ℝ) k)
  unfold ell at hi
  linarith only [h,hi]

lemma exp_neg_ten : Real.exp (-10) ≤ 1/20000 := by
  have h : (20000:ℝ) ≤ Real.exp 10 := by
    have hu : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [show (10:ℝ) = (↑(10:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 10)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

def qlo (k : ℕ) (R : ℝ) : ℝ := (k:ℝ)*(69/100) + 1 - 2^k*R/640 - 7/20

lemma G_upper (k : ℕ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hq : 0 ≤ qlo k R) (hq2 : 10*s^2 ≤ (qlo k R)^2) :
    G s (Real.log (640/R)) ≤ 1/20000 := by
  unfold G
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hh : qlo k R ≤ Real.log (640/R) + t := by
        unfold qlo
        linarith only [log_lower k hR, ht.1, ell_window.2]
      apply le_trans _ exp_neg_ten
      apply Real.exp_le_exp.mpr
      exact neg_le_neg ((le_div_iff₀ (by positivity : 0 < s^2)).mpr
        (hq2.trans (pow_le_pow_left₀ hq hh 2)))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma Row.E_upper {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5) (ht : w.t ≤ -1) :
    w.E 640 ≤ 3/400000000 := by
  have hp := hw.2.2.2.2.2.1
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have h1 : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 3 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1,mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have h2 : w.t * Real.log 640 - 3*(Real.log 640)^2 / (8*w.s^2) ≤ -10 + -10 := by
    have h3 : 20 ≤ 3*(Real.log 640)^2 / (8*w.s^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [pow_le_pow_left₀ hp.le hs 2,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) log_base.le 2]
    linarith only [h3,log_base,mul_le_mul_of_nonneg_right ht
      (show 0 ≤ Real.log 640 by linarith only [log_base])]
  have h4 := Real.exp_le_exp.mpr h2
  rw [Real.exp_add] at h4
  unfold Row.E
  refine le_trans (mul_le_mul h1
    (h4.trans (mul_le_mul exp_neg_ten exp_neg_ten (Real.exp_pos _).le (by norm_num)))
    (Real.exp_pos _).le (by norm_num)) ?_
  norm_num

def Row.cap (w : Row) : ℝ :=
  w.p * (w.alpha*(1/20000)/640 + 1/3*(2*(3/400000000)/w.z))

lemma Row.endpoint (k : ℕ) {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5)
    (ht : w.t ≤ -1) (hq : 0 ≤ qlo k w.R) (hq2 : 10*w.s^2 ≤ (qlo k w.R)^2) :
    w.used 640 ≤ w.cap := by
  have hp := hw.1.le
  have hz := hw.2.2.2.2.2.2.2.1
  have hR : 0 < w.R := by linarith only [hw.2.1]
  have ha : 0 ≤ w.alpha := by linarith only [hw.2.2.2.1]
  have hg := G_upper k hR hw.2.2.2.2.2.1 hq hq2
  have he := Row.E_upper hw hs ht
  have hE : 0 ≤ w.E 640 := mul_nonneg
    (div_nonneg (mul_nonneg hw.2.2.2.2.2.1.le (Real.sqrt_nonneg _)) ell_pos.le)
    (Real.exp_pos _).le
  unfold Row.used Row.cap
  rw [(w.D_tail (le_refl 640)).1, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ hp
  apply add_le_add
  · exact div_le_div_of_nonneg_right (mul_le_mul (by linarith only [Row.M_le hw])
      hg (G_nn _ _) ha) (by norm_num)
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_le hw) (by norm_num)
    · gcongr

theorem endpoint : 2*plateau ≤ m 640 := by
  have h1 := Row.endpoint 4 regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [qlo,row1]) (by norm_num [qlo,row1])
  have h2 := Row.endpoint 3 regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [qlo,row2]) (by norm_num [qlo,row2])
  have h3 := Row.endpoint 2 regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [qlo,row3]) (by norm_num [qlo,row3])
  have h4 := Row.endpoint 2 regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [qlo,row4]) (by norm_num [qlo,row4])
  have hc : row1.cap + row2.cap + row3.cap + row4.cap ≤ 1/5000 := by
    norm_num [Row.cap, row1, row2, row3, row4]
  unfold m plateau
  linarith only [hc,h1,h2,h3,h4]

theorem coverage_tail {r : ℝ} (hr : 640 ≤ r) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r :=
  unbounded_coverage hr endpoint

end Peng.Cert
