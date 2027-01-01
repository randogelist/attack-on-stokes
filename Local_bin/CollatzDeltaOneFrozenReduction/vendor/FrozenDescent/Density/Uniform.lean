/- Adapted from Level.Descent.Density.Uniform by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Near

/-! The prefix averages vary by o(1) over each fixed multiplicative interval. -/

@[expose] public section
namespace CollatzLocal.Descent
open Filter Topology
variable {F : ℕ → Prop} {a b n x : ℕ} {δ : ℝ}

private theorem across (F : ℕ → Prop) (hx : 0 < x) (h : x ≤ n)
    (hr : (n:ℝ) ≤ (1+δ) * x) (hd : 0 < δ) :
    average F x ≤ average F n + δ := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  apply le_of_mul_le_mul_right _ hx'
  rw [average_mul]
  calc
    _ ≤ tally F n := tally_mono F h
    _ = average F n * n := (average_mul ..).symm
    _ ≤ average F n * ((1+δ) * x) := mul_le_mul_of_nonneg_left hr (average_mem ..).1
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(average_mem F n).2]) hx'.le

private theorem powers_approx (ha : Dilation F a) (hd : 0 < δ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ K, |average F (a^j*n) - average F n| < δ := by
  induction K with
  | zero =>
    filter_upwards with n j hj
    simp [show j = 0 by omega, hd]
  | succ k ih =>
    have ht := Metric.tendsto_nhds.1 (ha.pow (k+1)).approx δ hd
    filter_upwards [ih,ht] with n hn hu j hj
    rcases hj.eq_or_lt with rfl|lt
    · simpa only [Real.dist_eq,sub_zero] using hu
    · exact hn j (by omega)

private theorem compare_pair (F : ℕ → Prop) (hb : 0 < b) (hn : 0 < n) (hd : 0 < δ)
    (hl : (a:ℝ) / b ≤ (x:ℝ) / n)
    (hu : (x:ℝ) / n ≤ (1 + δ) * (a / (b:ℝ))) :
    average F (a*n) ≤ average F (b*x) + δ := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hb' hn'] at hl
  rw [← mul_div_assoc,div_le_div_iff₀ hn' hb'] at hu
  rw [mul_comm (x:ℝ)] at hl hu
  have hm : a*n ≤ b*x := by exact_mod_cast hl
  by_cases ha : 0 < a
  · apply across F (Nat.mul_pos ha hn) hm _ hd
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith
  · simp only [show a = 0 by omega,zero_mul]
    have h : average F 0 = 0 := by simp [average]
    rw [h]
    exact add_nonneg (average_mem ..).1 hd.le

private theorem compare_reverse (F : ℕ → Prop) (hb : 0 < b) (hn : 0 < n) (hx : 0 < x)
    (hd : 0 < δ) (hl : (x:ℝ) / n ≤ (a:ℝ) / b)
    (hu : (a:ℝ) / b ≤ (1+δ) * (x / (n:ℝ))) :
    average F (b*x) ≤ average F (a*n) + δ :=
  by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    rw [div_le_div_iff₀ hn' hb',mul_comm (x:ℝ)] at hl
    rw [← mul_div_assoc,div_le_div_iff₀ hb' hn'] at hu
    apply across F (Nat.mul_pos hb hx) (by exact_mod_cast hl) _ hd
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith

theorem uniform_average (hf : Stable F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, n ≤ x → x ≤ 6*n → |average F x - average F n| ≤ ε := by
  let d := ε/3
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a,b,ha,hb,hr,hr'⟩ := close_dilations hf hd
  let R := (a:ℝ)/b
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 6 hr
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((powers_approx ha hd k).and (powers_approx hb hd k))
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop j] with n hn hjn x hnx hx
  have hx0 := hn.trans_le hnx
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ x/n := (one_le_div hn').mpr (by exact_mod_cast hnx)
  have h6 : (x:ℝ)/n ≤ 6 := (div_le_iff₀ hn').mpr (by exact_mod_cast hx)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near h1 hr
  have hiK : i < k := by
    by_contra! hh
    exact (not_lt_of_ge ((pow_le_pow_right₀ hr.le hh).trans (hi.trans h6))) hk
  have lo : (x:ℝ)/n ≤ (1+d) * R^i := by
    rw [pow_succ'] at hi'
    exact hi'.le.trans (mul_le_mul_of_nonneg_right hr' (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
  have up : R^(i+1) ≤ (1+d)*((x:ℝ)/n) := by
    rw [pow_succ']
    exact mul_le_mul hr' hi (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by positivity)
  have eq (l : ℕ) : (a:ℝ)^l / (b:ℝ)^l = R^l := (div_pow ..).symm
  have hL := compare_pair (a := a^i) (b := b^i) (x := x) F (pow_pos hb.1 _) hn hd
    (by rw [Nat.cast_pow,Nat.cast_pow,eq]; exact hi)
    (by rw [Nat.cast_pow,Nat.cast_pow,eq]; exact lo)
  have hU := compare_reverse (a := a^(i+1)) (b := b^(i+1)) F (pow_pos hb.1 _) hn hx0 hd
    (by rw [Nat.cast_pow,Nat.cast_pow,eq]; exact hi'.le)
    (by rw [Nat.cast_pow,Nat.cast_pow,eq]; exact up)
  have ho := (hj n hjn).1
  have ho' := (hj x (hjn.trans hnx)).2
  have H : ε = 3*d := by unfold d; ring
  rw [abs_sub_le_iff]
  constructor
  · linarith only [H,hU,abs_lt.mp (ho _ hiK),abs_lt.mp (ho' _ hiK)]
  · linarith only [H,hL,abs_lt.mp (ho i hiK.le),abs_lt.mp (ho' i hiK.le)]

end CollatzLocal.Descent
end
