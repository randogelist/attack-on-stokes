import Certificate

/-!
The infinite tail of the certificate. No numerical enclosure at infinity is assumed.
-/
noncomputable section
namespace Peng.Cert
open Real MeasureTheory

lemma demand_tail {r : ℝ} (hr : 640 ≤ r) : demand r ≤ plateau := by
  have hp : 0 < r := by linarith
  have hq : 0 < 1/r := by positivity
  have hu : 1/r ≤ 1/640 := one_div_le_one_div_of_le (by norm_num) hr
  have hu' := mul_le_mul_of_nonneg_left hu hq.le
  have hs : 1+(1/r)/3 ≤ Real.sqrt (1+1/r) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith
  unfold demand
  rw [show 1/r^2 = (1/r)^2 by ring]
  apply (div_le_iff₀ (mul_pos L_pos (by positivity))).mpr
  unfold plateau L
  nlinarith

lemma log_base : 6 < Real.log 640 := by
  have g : Real.log ((2:ℝ)^9) ≤ Real.log 640 := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at g
  norm_num at g
  have h := ell_window.1
  unfold ell at h
  linarith

lemma log_bounds {r : ℝ} (hr : 640 ≤ r) :
    6 < Real.log r ∧ Real.log 640 ≤ Real.log r := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<640) hr
  exact ⟨log_base.trans_le hh,hh⟩

lemma exp_tilt {x y t s : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) (ht : t ≤ 2)
    (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (t*y - 3*y^2/(8*s^2)) ≤ Real.exp (t*x - 3*x^2/(8*s^2)) := by
  apply Real.exp_le_exp.mpr
  have hh : t*(8*s^2) ≤ 3*(x+y) := by
    have hu := mul_le_mul_of_nonneg_right ht (show 0 ≤ 8*s^2 by positivity)
    nlinarith [sq_nonneg (1-s)]
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy)
  field_simp
  nlinarith only [he]

lemma Row.E_tail {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    w.E r ≤ w.E 640 ∧ w.E (1/r) ≤ w.E (1/640) := by
  obtain ⟨_,_,_,_,_,hs,hs',_,hlo,hhi⟩ := hw
  have he := (log_bounds hr).2
  have hpos : 0 ≤ w.s * Real.sqrt (2*Real.pi/3) / ell :=
    div_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg _)) ell_pos.le
  unfold Row.E
  constructor
  · exact mul_le_mul_of_nonneg_left (exp_tilt log_base.le he hhi hs hs') hpos
  · apply mul_le_mul_of_nonneg_left _ hpos
    simp only [one_div, Real.log_inv, neg_sq, mul_neg]
    simpa only [neg_mul] using exp_tilt log_base.le he (show -w.t ≤ 2 by linarith) hs hs'

lemma Row.D_tail (w : Row) {r : ℝ} (hr : 640 ≤ r) :
    w.D r = 0 ∧ w.D (1/r) = 0 := by
  have hl := (log_bounds hr).1
  have h0 : 1 - |Real.log r| / ell ≤ 0 := sub_nonpos.mpr
    ((one_le_div ell_pos).mpr (le_trans (by linarith [ell_window.2]) (le_abs_self _)))
  simp [Row.D, one_div, Real.log_inv, abs_neg, max_eq_right h0]

lemma Row.forward_G {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    G w.s (Real.log (r/w.R)) ≤ G w.s (Real.log (640/w.R)) := by
  have low := hw.2.1
  have high := hw.2.2.1
  have hp : 0 < w.R := by linarith
  have h2 : (2:ℝ) ≤ 640/w.R := (le_div_iff₀ hp).mpr (by linarith)
  have he := Real.log_le_log (by positivity : 0 < 640/w.R)
    (div_le_div_of_nonneg_right hr hp.le)
  have le : ell ≤ Real.log (640/w.R) := Real.log_le_log (by norm_num) h2
  apply div_le_div_of_nonneg_right _ ell_pos.le
  apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by linarith [hx.1, ell_pos]) (by linarith) _

lemma reverse_point {x y c s : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c)
    (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (y + -((-y-c)^2/s^2)) ≤ Real.exp (x + -((-x-c)^2/s^2)) := by
  apply Real.exp_le_exp.mpr
  have hh : s^2 ≤ y+x+2*c := by nlinarith
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy)
  field_simp
  nlinarith only [he]

lemma Row.reverse_G {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    r * G w.s (Real.log ((1/r)/w.R)) ≤ 640 * G w.s (Real.log ((1/640)/w.R)) := by
  obtain ⟨_,hR,_,_,_,hs,hs',_,_,_⟩ := hw
  have hRp : 0 < w.R := by linarith
  have hp : 0 < r := by linarith
  have hc : ell ≤ Real.log w.R := Real.log_le_log (by norm_num) hR
  unfold G
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ell_pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have hb : 0 ≤ Real.log w.R - x := by linarith [ell_pos,hx.2]
  have z := reverse_point log_base.le (log_bounds hr).2 hb hs hs'
  rw [Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log (by norm_num : (0:ℝ)<640)] at z
  rw [Real.log_div (by positivity) hRp.ne', Real.log_div (by positivity) hRp.ne',
      one_div, one_div, Real.log_inv, Real.log_inv]
  simpa only [sub_sub_eq_add_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc,
    add_left_comm, add_comm] using z

lemma Row.used_tail {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    w.used r ≤ w.used 640 ∧ w.used (1/r) ≤ w.used (1/640) := by
  have p := hw.1.le
  have hz := hw.2.2.2.2.2.2.2.1
  have hB := w.B_nn
  have hm := sub_nonneg.mpr (Row.M_ge hw)
  have he := Row.E_tail hw hr
  have hd := w.D_tail hr
  have hd0 := w.D_tail (le_refl 640)
  have hrp : 0 < r := by linarith
  unfold Row.used
  rw [hd.1, hd.2, hd0.1, hd0.2]
  constructor
  · apply mul_le_mul_of_nonneg_left _ p
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Row.forward_G hw hr) hm) hrp.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hm (G_nn _ _)) (by norm_num) hr)
    · gcongr
      exact he.1
  · apply mul_le_mul_of_nonneg_left _ p
    apply add_le_add
    · have cmp := mul_le_mul_of_nonneg_left (Row.reverse_G hw hr) hm
      simp only [one_div, div_inv_eq_mul] at cmp ⊢
      linarith only [cmp]
    · gcongr
      exact he.2

theorem budget_tail {r : ℝ} (hr : 640 ≤ r) :
    m 640 ≤ m r ∧ m (1/640) ≤ m (1/r) := by
  have h1 := Row.used_tail regular1 hr
  have h2 := Row.used_tail regular2 hr
  have h3 := Row.used_tail regular3 hr
  have h4 := Row.used_tail regular4 hr
  unfold m
  constructor <;> linarith only [h1.1,h2.1,h3.1,h4.1,h1.2,h2.2,h3.2,h4.2]

end Peng.Cert
