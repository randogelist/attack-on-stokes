import FRONTIER10C.Spine.Tails

/-!
The binary prefix gives the limiting factor in the logarithmic order.
The Stirling lower bound and elementary factorial upper bound have the
same limit after normalization. The tail changes the outer logarithm by
a term converging to log (-log t).
-/

set_option autoImplicit false
open Filter Topology

namespace FRONTIER10C
noncomputable section

private theorem decoding_bits_summable (w : Path) :
    Summable (fun l : ℕ => (if w l then (1 : ℝ) else 0) / 2 ^ (l + 1)) := by
  have hg : Summable (fun l : ℕ => (1 / 2 : ℝ) ^ (l + 1)) :=
    (summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le ?_ ?_ hg
  · intro l
    split <;> positivity
  · intro l
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity)

private theorem decoding_prefix (w : Path) (n : ℕ) :
    (key w n : ℝ) / 2 ^ n =
      1 + ∑ l ∈ Finset.range n, (if w l then (1 : ℝ) else 0) / 2 ^ (l + 1) := by
  induction n with
  | zero => simp [key]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, key]
    cases hw : w n <;> simp [hw, pow_succ] <;> field_simp <;> ring

theorem decoding_key (w : Path) :
    Tendsto (fun n : ℕ => (key w n : ℝ) / 2 ^ n) atTop (𝓝 (1 + bits w)) := by
  unfold bits
  exact ((decoding_bits_summable w).hasSum.tendsto_sum_nat.const_add (1 : ℝ)).congr'
    (Eventually.of_forall fun n => (decoding_prefix w n).symm)

private theorem decoding_marker_bounds (w : Path) (n : ℕ) :
    (key w n : ℝ) * ((n : ℝ) * Real.log 2 - 1) ≤ Real.log (marker w n : ℝ) ∧
    Real.log (marker w n : ℝ) ≤ (key w n : ℝ) * ((n : ℝ) * Real.log 2 + Real.log 2) := by
  have hk : 0 < (key w n : ℝ) := by exact_mod_cast key_pos w n
  have hl : (n : ℝ) * Real.log 2 ≤ Real.log (key w n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (key_bounds w n).1)
  have hu : Real.log (key w n : ℝ) ≤ (n : ℝ) * Real.log 2 + Real.log 2 := by
    have hu' : (key w n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (key_bounds w n).2.le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      Real.log_le_log hk hu'
  constructor
  · have hs := Stirling.le_log_factorial_stirling (key_pos w n).ne'
    have hπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [mul_sub, mul_one]
    unfold marker
    linarith only [hs, hπ, Real.log_natCast_nonneg (key w n),
      mul_le_mul_of_nonneg_left hl hk.le]
  · have hm : 0 < (marker w n : ℝ) := by exact_mod_cast marker_pos w n
    have hp : (marker w n : ℝ) ≤ (key w n : ℝ) ^ key w n := by
      unfold marker
      exact_mod_cast Nat.factorial_le_pow (key w n)
    have hlog := Real.log_le_log hm hp
    rw [Real.log_pow] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left hu hk.le)

private theorem decoding_nlog :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
  (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop).atTop_mul_const (Real.log_pos (by norm_num))

private theorem decoding_denominator :
    Tendsto (fun n : ℕ => (n : ℝ) * 2 ^ n * Real.log 2) atTop atTop := by
  refine tendsto_atTop_mono ?_ decoding_nlog
  intro n
  have hs : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg n) hs) (Real.log_pos (by norm_num)).le

theorem decoding_log_marker (w : Path) :
    Tendsto (fun n : ℕ => Real.log (marker w n : ℝ) / ((n : ℝ) * 2 ^ n * Real.log 2))
      atTop (𝓝 (1 + bits w)) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl : Tendsto (fun n : ℕ =>
      (key w n : ℝ) / 2 ^ n * (1 - 1 / ((n : ℝ) * Real.log 2)))
      atTop (𝓝 (1 + bits w)) := by
    simpa only [sub_zero, mul_one] using
      (decoding_key w).mul (hone.sub (decoding_nlog.const_div_atTop 1))
  have hu : Tendsto (fun n : ℕ =>
      (key w n : ℝ) / 2 ^ n * (1 + Real.log 2 / ((n : ℝ) * Real.log 2)))
      atTop (𝓝 (1 + bits w)) := by
    simpa only [add_zero, mul_one] using
      (decoding_key w).mul (hone.add (decoding_nlog.const_div_atTop (Real.log 2)))
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ = (key w n : ℝ) * ((n : ℝ) * Real.log 2 - 1) /
          ((n : ℝ) * 2 ^ n * Real.log 2) := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (decoding_marker_bounds w n).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (key w n : ℝ) * ((n : ℝ) * Real.log 2 + Real.log 2) /
          ((n : ℝ) * 2 ^ n * Real.log 2) :=
        div_le_div_of_nonneg_right (decoding_marker_bounds w n).2 (by positivity)
      _ = _ := by field_simp <;> ring

theorem decoding_log_ratio (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (w : Path) :
    Tendsto (fun n : ℕ => Real.log (1 / tail t (w,0) n) / (marker w n : ℝ))
      atTop (𝓝 (-Real.log t)) := by
  have hm : Tendsto (fun n : ℕ => (marker w n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (marker_strict w).tendsto_atTop
  have he := (tails_log_error t ht ht1 w).div_atTop hm
  have h : Tendsto (fun n : ℕ =>
      (1 + (Real.log (tail t (w,0) n) / Real.log t - (marker w n : ℝ)) /
        (marker w n : ℝ)) * (-Real.log t)) atTop (𝓝 (-Real.log t)) := by
    simpa only [add_zero, one_mul] using (he.const_add (1 : ℝ)).mul_const (-Real.log t)
  apply h.congr'
  filter_upwards with n
  have hp : 0 < (marker w n : ℝ) := by exact_mod_cast marker_pos w n
  have ht' := (Real.log_neg ht ht1).ne
  rw [one_div, Real.log_inv]
  field_simp <;> ring

theorem decoding_loglog (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (w : Path) :
    Tendsto (fun n : ℕ => Real.log (Real.log (1 / tail t (w,0) n)) /
      ((n : ℝ) * 2 ^ n * Real.log 2)) atTop (𝓝 (1 + bits w)) := by
  have h := decoding_log_ratio t ht ht1 w
  have hpos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht ht1)
  have hl := ((h.log hpos.ne').div_atTop decoding_denominator).add (decoding_log_marker w)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [h.eventually (lt_mem_nhds hpos)] with n hn
  have hp : 0 < (marker w n : ℝ) := by exact_mod_cast marker_pos w n
  have hx : Real.log (1 / tail t (w,0) n) ≠ 0 := by
    change 0 < Real.log (1 / tail t (w,0) n) / (marker w n : ℝ) at hn
    intro hx
    rw [hx, zero_div] at hn
    exact (lt_irrefl _) hn
  rw [Real.log_div hx hp.ne', ← add_div, sub_add_cancel]

theorem decoding_E04 : E04 := by
  intro t ht ht1 w
  exact ⟨decoding_loglog t ht ht1 w, tails_rounding t ht ht1 w⟩

end
end FRONTIER10C
