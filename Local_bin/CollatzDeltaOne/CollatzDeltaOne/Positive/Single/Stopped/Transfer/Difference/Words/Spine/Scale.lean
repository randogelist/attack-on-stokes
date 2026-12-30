import CollatzDeltaOne.Positive.Single.Stopped.Spine.NC

/-! Scale comparisons for the actual ranks in the B=0 application. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
set_option autoImplicit false
set_option maxHeartbeats 1300000

def remaining (r t : ℕ) := t - 805*r/1000
def middle (r t : ℕ) := 795*remaining r t/1000

private theorem exp_base : (27/10:ℝ)^27 ≤ Real.exp 27 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (show (27/10:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 27
  rw [← Real.exp_nat_mul] at h
  simpa only [Nat.cast_ofNat,mul_one] using h

private theorem fourth_growth {x : ℝ} (hx : 27 ≤ x) :
    50 * (23*x^2)^2 ≤ 154/1000 * Real.exp x := by
  let d := (x-27)/4
  have hl : x ≤ 27 * Real.exp d := by
    have := Real.add_one_le_exp d
    unfold d at this ⊢
    linarith only [hx,this]
  have he : Real.exp x = Real.exp 27 * (Real.exp d)^4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    unfold d
    push_cast
    ring
  calc
    _ = (50*23^2)*x^4 := by ring
    _ ≤ (50*23^2)*(27 * Real.exp d)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl 4) (by norm_num)
    _ = (50*23^2*27^4)*(Real.exp d)^4 := by ring
    _ ≤ (154/1000 * Real.exp 27)*(Real.exp d)^4 := by
      exact mul_le_mul_of_nonneg_right (by linarith only [exp_base]) (by positivity)
    _ = _ := by rw [he]; ring

theorem scale_info {r t : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) :
    100000 ≤ r ∧ 1 ≤ Reserve.a (Real.log r) ∧ 0 < middle r t ∧
    (middle r t:ℝ) ≤ 164/1000 * Real.exp (Real.log r) ∧
    ∀ j : ℕ, (j:ℝ) ≤ 320 * Reserve.a (Real.log r) + 1 →
      50*((j:ℝ)+1)^2 ≤ middle r t := by
  have hr₀ := (Real.exp_pos _).trans_le hr
  have hx : 27 ≤ Real.log r := by
    have he := (Real.le_log_iff_exp_le hr₀).mpr hr
    unfold shifted at he
    linarith only [Reserve.x₀_bounds.1,he]
  have he := Real.exp_log hr₀
  have hbig : 100000 ≤ r := by
    have hb := Real.exp_le_exp.mpr hx
    rw [he] at hb
    exact_mod_cast (show (100000:ℝ) ≤ (r:ℝ) by linarith only [hb,exp_base])
  have hlo : 154*r ≤ 1000*middle r t := by unfold middle remaining; omega
  have hhi : 1000*middle r t ≤ 164*r := by unfold middle remaining; omega
  have ha : 1 ≤ Reserve.a (Real.log r) := by
    unfold Reserve.a
    nlinarith only [hx,sq_nonneg (Real.log r-27)]
  refine ⟨hbig,ha,by omega,?_,?_⟩
  · rw [he]
    have hm : 1000*(middle r t:ℝ) ≤ 164*r := by exact_mod_cast hhi
    linarith only [hm]
  · intro j hj
    have hu : (j:ℝ)+1 ≤ 23*(Real.log r)^2 := by
      unfold Reserve.a at hj
      nlinarith only [hj,hx,sq_nonneg (Real.log r)]
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
      (by norm_num : (0:ℝ) ≤ 50)
    have hl := hb.trans (fourth_growth hx)
    rw [he] at hl
    have hm : 154*(r:ℝ) ≤ 1000*(middle r t:ℝ) := by exact_mod_cast hlo
    linarith only [hm,hl]

private theorem word_modulus {q l : ℕ} (h : 397*q ≤ 250*l) : 3^q ≤ 2^l := by
  have hp : ((3:ℕ)^q)^250 ≤ (2^l)^250 := by
    calc
      _ = ((3:ℕ)^250)^q := by rw [← pow_mul,← pow_mul,Nat.mul_comm q 250]
      _ ≤ ((2:ℕ)^397)^q := Nat.pow_le_pow_left (by norm_num) _
      _ = (2:ℕ)^(397*q) := (pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(250*l) := Nat.pow_le_pow_right (by decide) h
      _ = _ := by rw [Nat.mul_comm 250 l,pow_mul]
  exact le_of_not_gt fun h' => hp.not_gt (pow_lt_pow_left₀ h' (Nat.zero_le _) (by decide))

theorem middle_modulus {r t l : ℕ} (hr : 100000 ≤ r) (ht : r ≤ t)
    (hlen : l = 2*middle r t ∨ l+1 = 2*middle r t) :
    3^(remaining r t) ≤ 2^l := by
  apply word_modulus
  unfold middle at hlen
  unfold remaining at hlen ⊢
  omega

end CollatzDeltaOne.Positive.Single.Steering
end
