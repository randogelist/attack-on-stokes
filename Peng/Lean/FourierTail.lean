import FourierEnvelope

/-! Compact reduction of the concrete two-variable certificate. -/
noncomputable section
namespace Peng.Fourier

/-- Incoming coefficients for the two orientations. -/
def U (r : ℝ) := 2-interp (1+r)
def V (r : ℝ) := 2-interp (1+1/r)

/-- The corrected outgoing coefficient, with w = exp(s). -/
def available (r w : ℝ) :=
  r * interp r + 2*w^2/r - 4*w*F rows (Real.log r) (Real.log w)

def wanted (r w : ℝ) := r * demandSq r / (U r + V r / (r*w^2))

/-- The margin in equation (4), before interpolation error corrections. -/
def margin (r s : ℝ) :=
  r * interp r + 2*Real.exp (2*s)/r -
    4*Real.exp s*F rows (Real.log r) s -
    r*demandSq r / (U r + V r / (r*Real.exp (2*s)))

def CompactScalar : Prop :=
  ∀ r s : ℝ, 1 < r → r ≤ 5000 → -3 ≤ s → s ≤ 5 → 0 ≤ margin r s

theorem U_range (r : ℝ) : 9/10 ≤ U r ∧ U r ≤ 8/5 := by
  obtain ⟨hl,hu⟩ := interp_range (1+r)
  unfold U
  constructor <;> linarith

theorem V_range (r : ℝ) : 9/10 ≤ V r ∧ V r ≤ 8/5 := by
  obtain ⟨hl,hu⟩ := interp_range (1+1/r)
  unfold V
  constructor <;> linarith

theorem U_pos (r : ℝ) : 0 < U r := lt_of_lt_of_le (by norm_num) (U_range _).1
theorem V_pos (r : ℝ) : 0 < V r := lt_of_lt_of_le (by norm_num) (V_range _).1

theorem window (ok : CompactScalar) {r w : ℝ}
    (hr : 1 < r) (hr' : r ≤ 5000) (hw : 0 < w)
    (hl : -3 ≤ Real.log w) (hu : Real.log w ≤ 5) :
    wanted r w ≤ available r w := by
  have he : Real.exp (2*Real.log w) = w^2 := by rw [two_mul,Real.exp_add,Real.exp_log hw,sq]
  have h := ok r (Real.log w) hr hr' hl hu
  rw [margin,he,Real.exp_log hw] at h
  exact sub_nonneg.mp h

theorem test_of_wanted {r z : ℝ} (hr : 0 < r) (hz : 0 < z)
    (h : wanted r (r*z) ≤ available r (r*z)) : Test rows interp r z := by
  have hu := U_pos r
  have hv := V_pos r
  unfold wanted available at h
  rw [show r*(r*z)^2 = r^3*z^2 by ring] at h
  have he : r * interp r + 2*(r*z)^2/r - 4*(r*z)*F rows (Real.log r) (Real.log (r*z)) =
      r * (interp r + 2*z^2 - 4*z*F rows (Real.log r) (Real.log (r*z))) := by
    field_simp
  rw [he, div_le_iff₀ (by positivity), mul_assoc r] at h
  exact le_of_mul_le_mul_left h hr

theorem ratio_tail {r w : ℝ} (hr : 5000 ≤ r) (hw : 0 < w) :
    wanted r w ≤ available r w := by
  have hrp : 0 < r := by linarith
  have hv := V_pos r
  have hu : U r = 1 := by rw [U,interp_tail (by linarith)]; norm_num
  have hV : 1 ≤ U r + V r / (r*w^2) := by rw [hu]; exact le_add_of_nonneg_right (by positivity)
  have hn := demand_lower hrp
  calc
    wanted r w ≤ r*demandSq r := by
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hV)).mpr
      exact le_mul_of_one_le_right (mul_nonneg hrp.le (by linarith only [hn])) hV
    _ ≤ r*(99955/100000) := mul_le_mul_of_nonneg_left (demand_tail hr) hrp.le
    _ ≤ available r w := by
      rw [available,interp_tail hr]
      linarith only [hr,weighted_F_bound (Real.log r) hw,show 0 ≤ 2*w^2/r by positivity]

private theorem baseline (ok : CompactScalar) {r : ℝ} (hr : 15 ≤ r) (hr' : r ≤ 5000) :
    r * demandSq r / (U r + V r / r) ≤ r * interp r + 1 := by
  have h := window ok (show 1 < r by linarith) hr' (by norm_num : (0:ℝ) < 1)
    (by norm_num) (by norm_num)
  rw [wanted,available,one_pow,mul_one,mul_one,Real.log_one] at h
  have hv : 2/r ≤ 2/15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  linarith only [h,hv,(abs_le.mp (F_bound (Real.log r) 0)).1]

private theorem low_den {w : ℝ} (r : ℝ) (hr : 0 < r) (hw : 0 < w) (h : w ≤ 1/19) :
    361 * V r / r ≤ V r / (r*w^2) := by
  have hv := V_pos r
  have hs : 361*w^2 ≤ 1 := by linarith only [pow_le_pow_left₀ hw.le h 2]
  field_simp
  linarith only [hs]

private theorem low_cost {r : ℝ} (hr : 15 ≤ r) :
    r * demandSq r / (U r + 361*V r/r) + 2 ≤ r * demandSq r / (U r + V r/r) := by
  have hrp : 0 < r := by linarith
  have hu := U_pos r
  have hv := V_pos r
  have hc : V r / r ≤ 8/75 := (div_le_iff₀ hrp).mpr (by linarith only [hr,(V_range r).2])
  have hd : 361 * V r / r ≤ 39 :=
    (div_le_iff₀ hrp).mpr (by linarith only [hr,(V_range r).2])
  have h1 : U r + V r / r ≤ 2 := by linarith only [hc,(U_range r).2]
  have h2 : U r + 361*V r/r ≤ 41 := by linarith only [hd,(U_range r).2]
  have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have h4 := mul_le_mul (demand_lower hrp) (V_range r).1 (by norm_num) (by linarith [demand_lower hrp])
  rw [add_comm,← le_sub_iff_add_le,div_sub_div _ _ (by positivity) (by positivity),
    le_div_iff₀ (by positivity)]
  have he : r*demandSq r*(U r+361*V r/r)-r*demandSq r*(U r+V r/r) =
      360*(demandSq r*V r) := by field_simp; ring
  linarith only [h3,h4,he]

private theorem high_cost {r : ℝ} (hr : 15 ≤ r) :
    r * demandSq r / U r ≤ r * demandSq r / (U r + V r/r) + 4 := by
  have hrp : 0 < r := by linarith
  have hu := U_pos r
  have hv := V_pos r
  have h1 := mul_le_mul (U_range r).1 ((U_range r).1.trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ V r / r))) (by norm_num) hu.le
  have h2 := mul_le_mul (demand_middle hr) (V_range r).2 hv.le (by norm_num)
  rw [add_comm,← sub_le_iff_le_add,div_sub_div _ _ (by positivity) (by positivity),
    div_le_iff₀ (by positivity)]
  have he : r*demandSq r*(U r+V r/r)-r*demandSq r*U r =
      demandSq r*V r := by field_simp; ring
  linarith only [h1,h2,he]


theorem low_tail (ok : CompactScalar) {r w : ℝ} (hr : 1 < r) (hr' : r ≤ 5000)
    (hw : 0 < w) (h : Real.log w ≤ -3) :
    wanted r w ≤ available r w := by
  have hrp : 0 < r := by linarith
  have hu := U_pos r
  have hv := V_pos r
  have hn := demand_lower hrp
  have hp : 0 ≤ r*demandSq r := mul_nonneg hrp.le (by linarith)
  have hl := lower_amplitude hw h
  have hwf : 4*w*F rows (Real.log r) (Real.log w) ≤ 1/25 := by
    have := mul_le_mul_of_nonneg_left ((abs_le.mp (F_bound (Real.log r) (Real.log w))).2)
      (by positivity : 0 ≤ 4*w)
    linarith only [this,hl]
  have hs : 0 ≤ 2*w^2/r := by positivity
  have hk := low_den r hrp hw hl
  rcases le_total r 15 with hrm | hrm
  · have hb : 18 ≤ U r + V r / (r*w^2) := by
      have he : 18 ≤ 361*V r/r :=
        (le_div_iff₀ hrp).mpr (by linarith only [hrm,(V_range r).1])
      linarith only [hu,hk,he]
    calc
      wanted r w ≤ r*demandSq r / 18 := div_le_div_of_nonneg_left hp (by norm_num) hb
      _ ≤ r*6 / 18 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (demand_upper hr.le) hrp.le) (by norm_num)
      _ ≤ available r w := by
        unfold available
        linarith only [hs,hwf,hr,mul_le_mul_of_nonneg_left (interp_range r).1 hrp.le]
  · have hc : wanted r w ≤ r * demandSq r / (U r + 361*V r/r) :=
      div_le_div_of_nonneg_left hp (by positivity) (add_le_add_right hk _)
    unfold available
    linarith only [hc,low_cost hrm,baseline ok hrm hr',hwf,hs]

theorem high_tail (ok : CompactScalar) {r w : ℝ} (hr : 1 < r) (hr' : r ≤ 5000)
    (hw : 0 < w) (h : 5 ≤ Real.log w) :
    wanted r w ≤ available r w := by
  have hrp : 0 < r := by linarith
  have hu := U_pos r
  have hv := V_pos r
  have hn := demand_lower hrp
  have hp : 0 ≤ r*demandSq r := mul_nonneg hrp.le (by linarith)
  have hl := upper_amplitude hw h
  have hwf := weighted_F_bound (Real.log r) hw
  have hs := pow_le_pow_left₀ (by norm_num) hl 2
  have hk : wanted r w ≤ r * demandSq r / U r :=
    div_le_div_of_nonneg_left hp hu (le_add_of_nonneg_right (by positivity))
  unfold available
  rcases le_total r 15 with hrm | hrm
  · have he : 200 ≤ 2*w^2/r :=
      (le_div_iff₀ hrp).mpr (by linarith only [hrm,hs])
    have hd : r * demandSq r / U r ≤ 100 := by
      apply (div_le_iff₀ hu).mpr
      linarith only [mul_le_mul_of_nonneg_left (demand_upper hr.le) hrp.le, hrm, (U_range r).1]
    linarith only [hk,he,hd,hwf,mul_le_mul_of_nonneg_left (interp_range r).1 hrp.le,hr]
  · have he : 15/2 ≤ 2*w^2/r :=
      (le_div_iff₀ hrp).mpr (by linarith only [hr',hs])
    linarith only [hk,he,high_cost hrm,baseline ok hrm hr',hwf]

/-- Outside the compact rectangle the amplitude tails use only the test at
zero log amplitude. The large-ratio tail is independent of the test. -/
theorem tests_of_compact (ok : CompactScalar) :
    ∀ r z : ℝ, 1 < r → 0 < z → Test rows interp r z := by
  intro r z hr hz
  have hrp : 0 < r := by linarith
  have hw := mul_pos hrp hz
  apply test_of_wanted hrp hz
  rcases le_total 5000 r with h | h
  · exact ratio_tail h hw
  rcases le_total (Real.log (r*z)) (-3) with hl | hl
  · exact low_tail ok hr h hw hl
  rcases le_total 5 (Real.log (r*z)) with hu | hu
  · exact high_tail ok hr h hw hu
  exact window ok hr h hw hl hu

end Peng.Fourier
