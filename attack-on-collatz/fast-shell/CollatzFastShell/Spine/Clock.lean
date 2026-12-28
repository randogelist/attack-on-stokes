import CollatzFastShell.Spine.Defs

/-! BX44. The correction, first-hit clocks and simultaneous thresholds.
All inequalities here use natural logarithms. A finite set of unused odd
units accounts for the first fourteen charges. A decreasing geometric
allowance covers all later charges in inverse order. -/

namespace CollatzFastShell
noncomputable section
set_option autoImplicit false

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem clk_two_lower : (6848/10000 : ℝ) ≤ Real.log 2 := by
  exact le_trans (by norm_num : (6848/10000 : ℝ) ≤ 0.6931471803) Real.log_two_gt_d9.le

theorem clk_three_upper : 200 * Real.log 3 ≤ 317 * Real.log 2 := by
  have hNat : (3 : ℕ)^200 ≤ 2^317 := by decide
  have hCast : ((3^200 : ℕ) : ℝ) ≤ ((2^317 : ℕ) : ℝ) := Nat.cast_le.mpr hNat
  have hReal : (3 : ℝ)^(200 : ℕ) ≤ 2^(317 : ℕ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hCast
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 3^(200 : ℕ)) hReal
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  exact h

private theorem clk_three_lower : 25 * Real.log 2 ≤ 16 * Real.log 3 := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2^(25 : ℕ))
    (show (2 : ℝ)^(25 : ℕ) ≤ 3^(16 : ℕ) by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  exact h

theorem lambda_pos : 0 < Λ := by
  unfold Λ
  linarith only [clk_three_upper, log_two_pos]

theorem rate_log_two : 1 ≤ rate * Real.log 2 := by
  rw [rate, div_mul_eq_mul_div, le_div_iff₀ lambda_pos]
  unfold Λ
  linarith only [clk_three_lower, log_two_pos]

private theorem clk_walk_step (n i : ℕ) : walk n (i+1) = walk (C n) i :=
  Function.iterate_succ_apply C i n

private theorem clk_walk_last (n i : ℕ) : walk n (i+1) = C (walk n i) :=
  Function.iterate_succ_apply' C i n

private theorem clk_walk_add (n i j : ℕ) : walk n (i+j) = walk (walk n i) j := by
  unfold walk
  rw [Nat.add_comm i j, Function.iterate_add_apply]

private theorem clk_odds_add (n i j : ℕ) :
    odds n (i+j) = odds n i + odds (walk n i) j := by
  induction i generalizing n with
  | zero => simp [odds, walk]
  | succ i ih =>
    rw [Nat.succ_add]
    change n % 2 + odds (C n) (i+j) =
      n % 2 + odds (C n) i + odds (walk n (i+1)) j
    rw [clk_walk_step, ih, add_assoc]

private theorem clk_c_pos {n : ℕ} (h : 0 < n) : 0 < C n := by
  unfold C
  split <;> omega

private theorem clk_walk_pos {n : ℕ} (h : 0 < n) (i : ℕ) : 0 < walk n i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [clk_walk_last]; exact clk_c_pos ih

private def clk_err (n t : ℕ) : ℝ :=
  (t : ℝ) * Real.log 2 - (odds n t : ℝ) * (Real.log 2 + Real.log 3)
    - Real.log n + Real.log (walk n t)

private theorem clk_err_zero (n : ℕ) : clk_err n 0 = 0 := by
  simp [clk_err, odds, walk]

private theorem clk_err_add (n i j : ℕ) :
    clk_err n (i+j) = clk_err n i + clk_err (walk n i) j := by
  unfold clk_err
  rw [clk_odds_add, clk_walk_add]
  push_cast
  ring

private theorem clk_err_step (n i : ℕ) :
    clk_err n (i+1) = clk_err n 1 + clk_err (C n) i := by
  rw [Nat.add_comm i 1, clk_err_add, show walk n 1 = C n from rfl]

private theorem clk_even {n : ℕ} (hp : 0 < n) (h : n % 2 = 0) : clk_err n 1 = 0 := by
  have hc : (n : ℝ) = 2 * (C n : ℝ) := by
    exact_mod_cast (show n = 2 * C n by rw [C, if_pos h]; omega)
  have hcpos : (0 : ℝ) < C n := by exact_mod_cast clk_c_pos hp
  have he := congrArg Real.log hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hcpos.ne'] at he
  have ho : odds n 1 = 0 := by simp [odds, h]
  rw [clk_err, ho, show walk n 1 = C n from rfl, Nat.cast_one, Nat.cast_zero]
  linarith only [he]

private theorem clk_odd {n : ℕ} (hp : 0 < n) (h : n % 2 = 1) :
    0 ≤ clk_err n 1 ∧ clk_err n 1 ≤ 1 / (3 * (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hp
  have hc : (C n : ℝ) = 3 * (n : ℝ) + 1 := by
    exact_mod_cast (show C n = 3 * n + 1 by rw [C, if_neg (by omega : n % 2 ≠ 0)])
  have he : clk_err n 1 = Real.log (1 + 1/(3*(n : ℝ))) := by
    have ho : odds n 1 = 1 := by simp [odds, h]
    rw [clk_err, ho, show walk n 1 = C n from rfl, Nat.cast_one, hc]
    have hd : 0 < 3*(n : ℝ) := by positivity
    have hu : 0 < 3*(n : ℝ) + 1 := by positivity
    have hr : 1 + 1/(3*(n : ℝ)) = (3*(n : ℝ)+1)/(3*(n : ℝ)) := by
      rw [add_div, div_self hd.ne']
    rw [hr, Real.log_div hu.ne' hd.ne', Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hn.ne']
    ring
  rw [he]
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)), ?_⟩
  have hs := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(n : ℝ)) by positivity)
  linarith only [hs]

private theorem clk_err_nonneg {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 ≤ clk_err n t := by
  induction t generalizing n with
  | zero => simp [clk_err_zero]
  | succ t ih =>
    rw [clk_err_step]
    refine add_nonneg ?_ (ih (n := C n) (clk_c_pos hn))
    by_cases h : n % 2 = 0
    · exact (clk_even hn h).ge
    · exact (clk_odd hn (by omega)).1

private def clk_odd_data (n t : ℕ) : Prop :=
  ∀ i : ℕ, i < t → walk n i % 2 = 1 → 5 ≤ walk n i ∧ walk n i % 3 ≠ 0 ∧
    7 * odds (walk n i) (t-i) ≤ 2*(t-i)+12

private theorem clk_odd_tail {n t : ℕ} (h : clk_odd_data n (t+1)) :
    clk_odd_data (C n) t := by
  intro i hi ho
  have hh := h (i+1) (by omega)
  rw [clk_walk_step, show t+1-(i+1) = t-i by omega] at hh
  exact hh ho

private theorem clk_coarse {n t : ℕ} (hp : 0 < n) (ho : clk_odd_data n t) :
    clk_err n t ≤ (odds n t : ℝ) / 15 := by
  induction t generalizing n with
  | zero => simp [clk_err_zero, odds]
  | succ t ih =>
    have hh := ih (n := C n) (clk_c_pos hp) (clk_odd_tail ho)
    rw [clk_err_step, odds]
    by_cases h : n % 2 = 0
    · simpa only [h, clk_even hp h, zero_add] using hh
    · have h1 : n % 2 = 1 := by omega
      have h5 : 5 ≤ n := (ho 0 (by omega) h1).1
      have ha : 1 / (3*(n : ℝ)) ≤ 1/15 := by
        apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15)
        linarith only [show (5 : ℝ) ≤ n by exact_mod_cast h5]
      rw [h1, Nat.cast_add, Nat.cast_one]
      linarith only [ha, (clk_odd hp h1).2, hh]

private def clk_r : ℝ := 23/40

/-- At the q-th odd inverse, the available prefix credit gives
    n ≥ 2^(-6 + 4q/5), and consequently 1/n ≤ 64 (23/40)^q. -/
private theorem clk_geometric {n t : ℕ} (hp : 0 < n) (h : Hit n t)
    (ho : clk_odd_data n t) (hd : 7 * odds n t ≤ 2*t+12) :
    1 / (3*(n : ℝ)) ≤ (64/3 : ℝ) * clk_r^(odds n t) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hp
  have hr : 0 < clk_r := by norm_num [clk_r]
  have hpow := Real.log_nonneg
    (show (1 : ℝ) ≤ 2^(4 : ℕ) * clk_r^(5 : ℕ) by norm_num [clk_r])
  rw [Real.log_mul (by norm_num : (2 : ℝ)^(4 : ℕ) ≠ 0) (pow_pos hr 5).ne'] at hpow
  simp only [Real.log_pow, Nat.cast_ofNat] at hpow
  have hr' : 0 ≤ Real.log clk_r + 5/2 * Real.log 2 - Real.log 3 - 1/15 := by
    linarith only [hpow, clk_three_upper, clk_two_lower]
  have hb : 7 * (odds n t : ℝ) ≤ 2 * (t : ℝ) + 12 := by exact_mod_cast hd
  have ha := clk_coarse hp ho
  rw [clk_err, h.1, Nat.cast_one, Real.log_one] at ha
  have hlog : 1 ≤ (n : ℝ) * 2^6 * clk_r^(odds n t) := by
    apply (Real.log_nonneg_iff (show 0 < (n : ℝ) * 2^6 * clk_r^(odds n t)
      by positivity)).mp
    have hsix : 0 < (2 : ℝ)^(6 : ℕ) := by norm_num
    rw [Real.log_mul (mul_pos hn hsix).ne' (pow_pos hr (odds n t)).ne',
      Real.log_mul hn.ne' hsix.ne']
    simp only [Real.log_pow, Nat.cast_ofNat]
    have hq : (0 : ℝ) ≤ odds n t := by positivity
    linarith only [ha, mul_le_mul_of_nonneg_right hb log_two_pos.le, mul_nonneg hq hr']
  rw [div_le_iff₀ (by positivity : 0 < 3*(n : ℝ))]
  linarith only [hlog]

private def clk_base (q : ℕ) : ℝ :=
  ((min q 14 : ℕ) : ℝ)/129 +
    (64/3 : ℝ) * (clk_r^15 - clk_r^(q-14+15))/(1-clk_r)

private theorem clk_base_early {q : ℕ} (hq : q < 14) :
    clk_base (q+1) = clk_base q + 1/129 := by
  unfold clk_base
  rw [min_eq_left (show q+1 ≤ 14 by omega), min_eq_left (show q ≤ 14 by omega),
    show q+1-14 = 0 by omega, show q-14 = 0 by omega, Nat.cast_add, Nat.cast_one]
  ring

private theorem clk_base_late {q : ℕ} (hq : 14 ≤ q) :
    clk_base (q+1) = clk_base q + (64/3 : ℝ) * clk_r^(q+1) := by
  unfold clk_base
  rw [min_eq_right (show 14 ≤ q+1 by omega), min_eq_right hq,
    show q+1-14+15 = q+1+1 by omega, show q-14+15 = q+1 by omega,
    pow_succ clk_r (q+1)]
  unfold clk_r
  ring

private def clk_pool : Finset ℕ := {5,7,11,13,17,19,23,25,29,31,35,37,41}

private def clk_extra (n : ℕ) : ℝ := max (1/(3*(n : ℝ)) - 1/129) 0

private def clk_covers (n t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i : ℕ, i < t → walk n i % 2 = 1 → walk n i < 43 → walk n i ∈ S

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem clk_pool_covers {n t : ℕ} (ho : clk_odd_data n t) :
    clk_covers n t clk_pool := by
  intro i hi he hsmall
  obtain ⟨hl, hm, _⟩ := ho i hi he
  have hf : ∀ k : Fin 43, 5 ≤ k.val → k.val % 2 = 1 → k.val % 3 ≠ 0 →
      k.val ∈ clk_pool := by decide
  exact hf ⟨walk n i, hsmall⟩ hl he hm

private theorem clk_covers_tail {n t : ℕ} {S : Finset ℕ}
    (hc : clk_covers n (t+1) S) : clk_covers (C n) t S := by
  intro i hi he hs
  rw [← clk_walk_step] at he hs ⊢
  exact hc (i+1) (by omega) he hs

private theorem clk_covers_erase {n t : ℕ} {S : Finset ℕ}
    (h : Hit n (t+1)) (hc : clk_covers n (t+1) S) :
    clk_covers (C n) t (S.erase n) := by
  intro i hi ho hs
  refine Finset.mem_erase.mpr ⟨?_, clk_covers_tail hc i hi ho hs⟩
  intro he
  have hh := h.1
  rw [show t+1 = (i+1)+(t-i) by omega, clk_walk_add, clk_walk_step n i, he] at hh
  exact h.2 (t-i) (by omega) hh

private theorem clk_hit_tail {n t : ℕ} (h : Hit n (t+1)) : Hit (C n) t := by
  constructor
  · rw [← clk_walk_step]; exact h.1
  · intro i hi
    rw [← clk_walk_step]
    exact h.2 (i+1) (by omega)

private theorem clk_budget {n t : ℕ} {S : Finset ℕ} (hp : 0 < n)
    (h : Hit n t) (ho : clk_odd_data n t) (hc : clk_covers n t S) :
    clk_err n t ≤ clk_base (odds n t) + ∑ y ∈ S, clk_extra y := by
  induction t generalizing n S with
  | zero =>
    have he : clk_base 0 = 0 := by norm_num [clk_base]
    rw [clk_err_zero, odds, he, zero_add]
    exact Finset.sum_nonneg fun i _ => by unfold clk_extra; exact le_max_right _ _
  | succ t ih =>
    have hi := ih (n := C n) (S := S) (clk_c_pos hp)
      (clk_hit_tail h) (clk_odd_tail ho) (clk_covers_tail hc)
    rw [clk_err_step, odds]
    by_cases hz : n % 2 = 0
    · simpa only [hz, clk_even hp hz, zero_add] using hi
    have h1 : n % 2 = 1 := by omega
    rw [h1, Nat.add_comm 1 (odds (C n) t)]
    have hb := (clk_odd hp h1).2
    by_cases hq : odds (C n) t < 14
    · rw [clk_base_early hq]
      by_cases hs : n < 43
      · have hm : n ∈ S := hc 0 (by omega) h1 hs
        have hi' := ih (n := C n) (S := S.erase n) (clk_c_pos hp)
          (clk_hit_tail h) (clk_odd_tail ho) (clk_covers_erase h hc)
        have hw : 1/(3*(n : ℝ)) - 1/129 ≤ clk_extra n := le_max_left _ _
        have hh := Finset.sum_erase_add S clk_extra hm
        linarith only [hb, hi', hw, hh]
      · have ha : 1 / (3*(n : ℝ)) ≤ 1/129 := by
          apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 129)
          linarith only [show (43 : ℝ) ≤ n by exact_mod_cast (show 43 ≤ n by omega)]
        linarith only [hb, hi, ha]
    · have hlate : 14 ≤ odds (C n) t := by omega
      rw [clk_base_late hlate]
      have hd : 7 * odds n (t+1) ≤ 2*(t+1)+12 := (ho 0 (by omega) h1).2.2
      have ha := clk_geometric hp h ho hd
      rw [odds, h1, Nat.add_comm 1 (odds (C n) t)] at ha
      linarith only [hb, hi, ha]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem clk_cap (q : ℕ) :
    clk_base q + ∑ y ∈ clk_pool, clk_extra y ≤ 45/100 * Real.log 2 := by
  have hm : ((min q 14 : ℕ) : ℝ) ≤ 14 := by exact_mod_cast min_le_right q 14
  have hp : 0 ≤ clk_r^(q-14+15) := pow_nonneg (by norm_num [clk_r]) _
  have hx : (14 : ℝ)/129 + 64/3 * clk_r^15 / (1-clk_r) +
      (∑ y ∈ clk_pool, clk_extra y) ≤ (45/100 : ℝ) * (6848/10000) := by
    norm_num [clk_r, clk_pool, clk_extra, max_def, Finset.sum_insert]
  have hbase : clk_base q ≤ (14 : ℝ)/129 + 64/3 * clk_r^15 / (1-clk_r) :=
    add_le_add (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 129))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self (clk_r^15) hp) (by norm_num : (0 : ℝ) ≤ 64/3))
        (by norm_num [clk_r] : 0 ≤ 1-clk_r))
  exact (add_le_add hbase (le_refl (∑ y ∈ clk_pool, clk_extra y))).trans
    (hx.trans (mul_le_mul_of_nonneg_left clk_two_lower (by norm_num : (0 : ℝ) ≤ 45/100)))

private theorem clk_total_err {n t : ℕ} (hp : 0 < n) (h : Hit n t)
    (ho : clk_odd_data n t) : clk_err n t ≤ 45/100 * Real.log 2 :=
  (clk_budget hp h ho (clk_pool_covers ho)).trans (clk_cap _)

private theorem clk_prefix_err {n t i : ℕ} (hp : 0 < n) (hi : i ≤ t)
    (he : clk_err n t ≤ 45/100 * Real.log 2) :
    clk_err n i ≤ 45/100 * Real.log 2 := by
  have h := clk_err_nonneg (clk_walk_pos hp i) (t-i)
  have he' := clk_err_add n i (t-i)
  rw [Nat.add_sub_of_le hi] at he'
  linarith only [h, he', he]

private theorem clk_g_pos : 0 ≤ Real.log 2 + Real.log 3 :=
  add_nonneg log_two_pos.le (Real.log_nonneg (by norm_num))

private theorem clk_final {n t : ℕ} (h : Hit n t)
    (htot : 7 * odds n t + 2 ≤ 2*t)
    (he : clk_err n t ≤ 45/100 * Real.log 2) :
    (odds n t : ℝ) ≤ (Real.log n - (55/100 : ℝ)*Real.log 2) / Λ ∧
    (t : ℝ)+1 ≤ rate * Real.log n := by
  rw [clk_err, h.1, Nat.cast_one, Real.log_one] at he
  have hd : 7 * (odds n t : ℝ) + 2 ≤ 2*(t : ℝ) := by exact_mod_cast htot
  constructor
  · rw [le_div_iff₀ lambda_pos]
    unfold Λ
    linarith only [he, mul_le_mul_of_nonneg_right hd log_two_pos.le]
  · rw [rate, div_mul_eq_mul_div, le_div_iff₀ lambda_pos]
    unfold Λ
    linarith only [he, mul_le_mul_of_nonneg_right hd clk_g_pos,
      clk_three_lower, log_two_pos]

private theorem clk_before {n i : ℕ} {b : ℝ} (hn : 0 < n)
    (hb : 0 < b) (hu : b < walk n i)
    (hd : 7 * odds n i ≤ 2*i+20)
    (he : clk_err n i ≤ 45/100 * Real.log 2) :
    ((i+1 : ℕ) : ℝ) ≤ rate * Real.log ((n : ℝ)/b) + 31 := by
  have hlog := Real.log_lt_log hb hu
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 7 * (odds n i : ℝ) ≤ 2*(i : ℝ)+20 := by exact_mod_cast hd
  rw [clk_err] at he
  have hl : (i : ℝ)+1-31 ≤ rate * Real.log ((n : ℝ)/b) := by
    rw [Real.log_div hn'.ne' hb.ne',
      rate, div_mul_eq_mul_div, le_div_iff₀ lambda_pos]
    unfold Λ
    linarith only [hlog, he, mul_le_mul_of_nonneg_right hd' clk_g_pos,
      clk_three_upper, log_two_pos]
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hl]

private theorem clk_skipped (u : ℕ) (hu : u % 2 ≠ 0) : u ≤ C (C u) := by
  have hc : C u = 3*u+1 := by rw [C, if_neg hu]
  rw [hc, C, if_pos (by omega : (3*u+1) % 2 = 0)]
  omega

/-- A skipped odd output cannot immediately precede the first downward crossing. -/
private theorem clk_boundary {n i : ℕ} {b : ℝ} (hi : (walk n (i+1) : ℝ) ≤ b)
    (hmin : ∀ j : ℕ, j < i+1 → b < walk n j) :
    i = 0 ∨ walk n (i-1) % 2 = 0 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    rw [Nat.succ_sub_one]
    by_contra hn
    have hc : walk n k ≤ walk n (k+1+1) := by
      rw [clk_walk_last, clk_walk_last n k]
      exact clk_skipped _ hn
    have hu : (walk n k : ℝ) ≤ walk n (k+1+1) := by exact_mod_cast hc
    exact (hmin k (by omega)).not_ge (hu.trans hi)

/-- BX44 consumes the integer inequalities of the actual cut path, including
    the first step of a truncated EE arm. The odd-state hypotheses concern
    the remaining ordinary path from each odd input to 1. -/
theorem bx44 {n t : ℕ} (h : Hit n t) (hn : 2 ≤ n)
    (htot : 7 * odds n t + 2 ≤ 2*t)
    (hpref : ∀ i : ℕ, i ≤ t → (i = 0 ∨ walk n (i-1) % 2 = 0) →
      7 * odds n i ≤ 2*i+20)
    (hodd : ∀ i : ℕ, i < t → walk n i % 2 = 1 →
      5 ≤ walk n i ∧ walk n i % 3 ≠ 0 ∧
        7 * odds (walk n i) (t-i) ≤ 2*(t-i)+12) : Clocks n t := by
  classical
  have hp : 0 < n := by omega
  have he := clk_total_err hp h hodd
  have hh := clk_final h htot he
  refine ⟨?_, ?_, fun _ => hh, ?_⟩
  · rw [le_div_iff₀ lambda_pos]
    linarith only [(le_div_iff₀ lambda_pos).mp hh.1, log_two_pos]
  · linarith only [hh.2]
  · intro b hb hmax
    have hb' : 0 < b := by linarith only [hb]
    have hex : ∃ i : ℕ, i ≤ t ∧ (walk n i : ℝ) ≤ b := by
      refine ⟨t, le_rfl, ?_⟩
      rwa [h.1, Nat.cast_one]
    obtain ⟨i, hi, hmin⟩ :
        ∃ i : ℕ, (i ≤ t ∧ (walk n i : ℝ) ≤ b) ∧
          ∀ j : ℕ, j < i → b < walk n j := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      intro j hj
      apply lt_of_not_ge
      exact fun he' => Nat.find_min hex hj ⟨hj.le.trans (Nat.find_spec hex).1, he'⟩
    refine ⟨i, hi.1, hi.2, ?_⟩
    cases i with
    | zero =>
      have hl : 0 ≤ Real.log ((n : ℝ) / b) := Real.log_nonneg ((one_le_div hb').mpr hmax)
      have hr : 0 ≤ rate := div_nonneg (by norm_num : (0 : ℝ) ≤ 7/2) lambda_pos.le
      rw [Nat.cast_zero]
      exact add_nonneg (mul_nonneg hr hl) (by norm_num)
    | succ i =>
      have hit : i ≤ t := (Nat.le_succ i).trans hi.1
      exact clk_before hp hb' (hmin i (Nat.lt_succ_self i))
        (hpref i hit (clk_boundary hi.2 hmin)) (clk_prefix_err hp hit he)

end
end CollatzFastShell
