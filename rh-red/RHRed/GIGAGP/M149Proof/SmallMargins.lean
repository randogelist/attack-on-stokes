import RHRed.GIGAGP.M149Proof.ForwardExtra
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The 98 inequalities left by the n ≥ 256 reduction. On each interval of
moduli we use rational lower bounds r ≤ √q and s ≤ (65536 q)^(1/6),
and a rational upper bound u on log q. All certificate comparisons are
ordinary real inequalities proved by normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GPArithmetic.M149
noncomputable section
open Real

private theorem log2_low : (0.693 : ℝ) ≤ log 2 := by
  linarith only [Real.log_two_gt_d9]

private theorem log2_high : log 2 ≤ 0.694 := by
  linarith only [Real.log_two_lt_d9]

private theorem log_near_power (q k : ℕ) {b u : ℝ}
    (hq : 0 < (q : ℝ)) (hb : (q : ℝ) ≤ b)
    (hu : k * (0.694 : ℝ) + b / 2 ^ k - 1 ≤ u) : log q ≤ u := by
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < (q : ℝ) / 2 ^ k by positivity)
  rw [Real.log_div hq.ne' (by positivity), Real.log_pow] at hh
  linarith only [hh, hu, mul_le_mul_of_nonneg_left log2_high (Nat.cast_nonneg k),
    div_le_div_of_nonneg_right hb (show 0 ≤ (2 : ℝ) ^ k by positivity)]

private def threshold (q : ℕ) : ℝ := (q : ℝ) * (256 * (256 + q))

private theorem log_threshold (q : ℕ) {b u : ℝ}
    (hq : 0 < (q : ℝ)) (hb : (q : ℝ) ≤ b) (hu : log q ≤ u) :
    log (threshold q) ≤ u + 16 * 0.694 + b / 256 := by
  have h8 : log 256 ≤ 8 * 0.694 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
    linarith only [log2_high]
  have z := Real.log_le_sub_one_of_pos (show 0 < (256 + (q : ℝ)) / 256 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at z
  unfold threshold
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
  linarith only [hb, hu, z, h8]

private def eBound (a b r s u : ℝ) : ℝ :=
  (7 + 3 * u + (1 + u / 0.693) * (u + 16 * 0.694 + b / 256)) / (256 * r) +
    (26 + u) / (65536 * a) + (0.555 + 1.575 / s)

private def mBound (b r : ℝ) : ℝ := 4 * r / (6.83 + b / 64)

private theorem cost_bound (q : ℕ) {a b r s u : ℝ}
    (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b) (hl : log q ≤ u)
    (a1 : 1 ≤ a) (r0 : 0 < r) (s0 : 0 < s) (hr : r ^ 2 ≤ a)
    (hs : s ^ 6 ≤ 65536 * a) :
    explicitError q (threshold q) + powerLoss (threshold q) ≤ eBound a b r s u := by
  have a0 : 0 < a := by linarith
  have hq : 0 < (q : ℝ) := a0.trans_le ha
  have b0 := hq.trans_le hb
  have ht : 65536 * a ≤ threshold q := by
    unfold threshold
    linarith only [ha, sq_nonneg (q : ℝ)]
  have t1 : 1 ≤ threshold q := by linarith
  have hroot : 256 * r ≤ √(threshold q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by linarith)]
    linarith only [hr, ht]
  have hlog := Real.log_natCast_nonneg q
  have hu := hlog.trans hl
  have hquot : log q / log 2 ≤ u / 0.693 :=
    (div_le_div_of_nonneg_left hlog (by norm_num) log2_low).trans
      (div_le_div_of_nonneg_right hl (by norm_num))
  have hprod := mul_le_mul (add_le_add (le_refl (1 : ℝ)) hquot)
    (log_threshold q hq hb hl) (Real.log_nonneg t1) (by positivity)
  have he : explicitError q (threshold q) ≤
      (7 + 3 * u + (1 + u / 0.693) * (u + 16 * 0.694 + b / 256)) / (256 * r) +
      (26 + u) / (65536 * a) := by
    unfold explicitError
    apply add_le_add
    · exact (div_le_div_of_nonneg_right
        (add_le_add (add_le_add (le_refl (7 : ℝ)) (mul_le_mul_of_nonneg_left hl
          (show (0 : ℝ) ≤ 3 by norm_num))) hprod) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hroot)
    · exact (div_le_div_of_nonneg_right (add_le_add (le_refl (26 : ℝ)) hl)
        (by linarith : 0 ≤ threshold q)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)
  have hp : powerLoss (threshold q) ≤ 0.555 + 1.575 / s := by
    refine (powerLoss_anti (by positivity) (hs.trans ht)).trans ?_
    unfold powerLoss
    rw [← Real.rpow_natCast_mul s0.le,
      show (↑(6 : ℕ) : ℝ) * (-(1 : ℝ) / 6) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  exact add_le_add he hp

private theorem ratio_bound (q : ℕ) {a b r : ℝ}
    (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b)
    (a1 : 1 ≤ a) (r0 : 0 < r) (hr : r ^ 2 ≤ a) :
    mBound b r * q ≤ smallRatio q := by
  have hq : 0 < (q : ℝ) := by linarith
  have hs : r ≤ √(q : ℝ) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hq.le]; exact hr.trans ha) (by positivity)
  unfold mBound smallRatio
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity)
    (show 0 < 4 * (1 + (q : ℝ) / 256) + 2 * 1.415 by positivity)
    (show 4 * (1 + (q : ℝ) / 256) + 2 * 1.415 ≤ 6.83 + b / 64 by linarith)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hq.le]

private def IntervalCertificate (a b r s u : ℝ) : Prop :=
  1 ≤ a ∧ 0 < r ∧ 0 < s ∧ r ^ 2 ≤ a ∧ s ^ 6 ≤ 65536 * a ∧
  0 ≤ eBound a b r s u + u - 1.414 ∧
  ∀ x : ℝ, a ≤ x → x ≤ b →
    (eBound a b r s u + u - 1.414) * (x - 1) + 3 - u ≤ mBound b r * x

private def MarginAt (q : ℕ) : Prop :=
  explicitError q (threshold q) + powerLoss (threshold q) ≤
    smallRatio q / Nat.totient q - zeroCost q

private theorem from_interval {q : ℕ} {a b r s u : ℝ} (h : IntervalCertificate a b r s u)
    (hq : 3 ≤ q) (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b) (hl : log q ≤ u) :
    MarginAt q := by
  obtain ⟨a1, r0, s0, hr, hs, hpos, hx⟩ := h
  have he := cost_bound q ha hb hl a1 r0 s0 hr hs
  have hm := ratio_bound q ha hb a1 r0 hr
  have hp : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hlo : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr (by omega))
  have hhi : (Nat.totient q : ℝ) ≤ q - (1 : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Nat.totient q + 1 ≤ q from Nat.totient_lt q (by omega))
  unfold MarginAt
  rw [zeroCost, if_neg (by omega : q ≠ 2), le_sub_iff_add_le, le_div_iff₀ hp]
  have hcancel := div_mul_cancel₀ (3 - log q) hp.ne'
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hlo),
    mul_le_mul_of_nonneg_left hhi hpos, hx q ha hb, hcancel, hm]

private theorem at_two : MarginAt 2 := by
  have he := cost_bound 2 (a := 2) (b := 2) (r := 1.41) (s := 7) (u := 0.694)
    (by norm_num) (by norm_num) (by simpa using log2_high) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := ratio_bound 2 (a := 2) (b := 2) (r := 1.41)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold MarginAt
  rw [zeroCost, if_pos rfl, Nat.totient_two, Nat.cast_one, div_one]
  refine he.trans (le_sub_iff_add_le.mpr (le_trans ?_ hm))
  norm_num [mBound, eBound]

private theorem cert3 : IntervalCertificate 3 3 1.73 7.62 1.099 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert4 : IntervalCertificate 4 5 2 7.99 1.638 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert6 : IntervalCertificate 6 7 2.44 8.55 1.957 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert8 : IntervalCertificate 8 9 2.82 8.97 2.207 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert10 : IntervalCertificate 10 11 3.16 9.31 2.457 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert12 : IntervalCertificate 12 14 3.46 9.6 2.651 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert15 : IntervalCertificate 15 18 3.87 9.97 2.901 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert19 : IntervalCertificate 19 22 4.35 10.37 3.151 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert23 : IntervalCertificate 23 28 4.79 10.7 3.345 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert29 : IntervalCertificate 29 37 5.38 11.12 3.62625 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert38 : IntervalCertificate 38 51 6.16 11.64 3.960875 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert52 : IntervalCertificate 52 74 7.21 12.26 4.32025 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert75 : IntervalCertificate 75 99 8.66 13.03 4.6314375 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

/-- The full small-modulus numerical certificate, including q = 2. -/
theorem smallMargins_proved : SmallMargins := by
  intro q hq hq'
  change MarginAt q
  by_cases q2 : q = 2
  · subst q
    exact at_two
  have h3 : 3 ≤ q := by omega
  have q0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases top3 : q ≤ 3
  · have hb : (q : ℝ) ≤ 3 := by exact_mod_cast top3
    refine from_interval cert3 h3 (by exact_mod_cast (show 3 ≤ q by omega)) hb ?_
    have q3 : q = 3 := by omega
    rw [q3, Nat.cast_ofNat]
    linarith only [Real.log_three_lt_d9]
  by_cases h5 : q ≤ 5
  · have hb : (q : ℝ) ≤ 5 := by exact_mod_cast h5
    refine from_interval cert4 h3 (by exact_mod_cast (show 4 ≤ q by omega)) hb ?_
    exact log_near_power q 2 q0 hb (by norm_num)
  by_cases h7 : q ≤ 7
  · have hb : (q : ℝ) ≤ 7 := by exact_mod_cast h7
    refine from_interval cert6 h3 (by exact_mod_cast (show 6 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h9 : q ≤ 9
  · have hb : (q : ℝ) ≤ 9 := by exact_mod_cast h9
    refine from_interval cert8 h3 (by exact_mod_cast (show 8 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h11 : q ≤ 11
  · have hb : (q : ℝ) ≤ 11 := by exact_mod_cast h11
    refine from_interval cert10 h3 (by exact_mod_cast (show 10 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h14 : q ≤ 14
  · have hb : (q : ℝ) ≤ 14 := by exact_mod_cast h14
    refine from_interval cert12 h3 (by exact_mod_cast (show 12 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h18 : q ≤ 18
  · have hb : (q : ℝ) ≤ 18 := by exact_mod_cast h18
    refine from_interval cert15 h3 (by exact_mod_cast (show 15 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h22 : q ≤ 22
  · have hb : (q : ℝ) ≤ 22 := by exact_mod_cast h22
    refine from_interval cert19 h3 (by exact_mod_cast (show 19 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h28 : q ≤ 28
  · have hb : (q : ℝ) ≤ 28 := by exact_mod_cast h28
    refine from_interval cert23 h3 (by exact_mod_cast (show 23 ≤ q by omega)) hb ?_
    exact log_near_power q 5 q0 hb (by norm_num)
  by_cases h37 : q ≤ 37
  · have hb : (q : ℝ) ≤ 37 := by exact_mod_cast h37
    refine from_interval cert29 h3 (by exact_mod_cast (show 29 ≤ q by omega)) hb ?_
    exact log_near_power q 5 q0 hb (by norm_num)
  by_cases h51 : q ≤ 51
  · have hb : (q : ℝ) ≤ 51 := by exact_mod_cast h51
    refine from_interval cert38 h3 (by exact_mod_cast (show 38 ≤ q by omega)) hb ?_
    exact log_near_power q 6 q0 hb (by norm_num)
  by_cases h74 : q ≤ 74
  · have hb : (q : ℝ) ≤ 74 := by exact_mod_cast h74
    refine from_interval cert52 h3 (by exact_mod_cast (show 52 ≤ q by omega)) hb ?_
    exact log_near_power q 6 q0 hb (by norm_num)
  by_cases h99 : q ≤ 99
  · have hb : (q : ℝ) ≤ 99 := by exact_mod_cast h99
    refine from_interval cert75 h3 (by exact_mod_cast (show 75 ≤ q by omega)) hb ?_
    exact log_near_power q 7 q0 hb (by norm_num)
  omega

theorem comparison_of_remaining_bounds
    (hg : GridFormula) (hp : HigherPowerBound) (hf : FiniteComparisons)
    {q n : ℕ} (hq : 2 ≤ q) (hn : q < n) : A q n ≤ B q n :=
  comparison_of_grid_bounds hg hp smallMargins_proved hf hq hn

#print axioms smallMargins_proved
#print axioms comparison_of_remaining_bounds
end
end GPArithmetic.M149
