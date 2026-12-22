import FRONTIER10C.Spine.Statements

/-!
Geometric comparison for the sparse tails. The gap after depth n is at
least the current marker. After factoring out the leading term, all later
terms can therefore be charged to distinct indices in a single summable
weighted geometric series, beginning at an index at least n.
-/

set_option autoImplicit false
open Filter Topology

namespace FRONTIER10C
noncomputable section

private def tailWeight (t : ℝ) (j r : ℕ) : ℝ := (r : ℝ) ^ j * t ^ r

private theorem tailWeight_summable (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (j : ℕ) :
    Summable (tailWeight t j) := by
  have hn : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos ht]
  exact summable_pow_mul_geometric_of_norm_lt_one j hn

theorem tails_scale_pos (t : ℝ) (ht : 0 < t) (i : Coord) (n : ℕ) :
    0 < scale t i n := by
  have hm : 0 < (marker i.1 n : ℝ) := by exact_mod_cast marker_pos i.1 n
  unfold scale
  positivity

theorem tails_scale_summable (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (i : Coord) :
    Summable (scale t i) :=
  (tailWeight_summable t ht ht1 i.2).comp_injective (marker_strict i.1).injective

theorem tails_shift_summable (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (i : Coord) (n : ℕ) :
    Summable (fun l : ℕ => scale t i (n + l)) :=
  (tails_scale_summable t ht ht1 i).comp_injective
    (show Function.Injective (fun l : ℕ => n + l) from fun _ _ h => Nat.add_left_cancel h)

theorem tails_base_le (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (i : Coord) (n : ℕ) :
    scale t i n ≤ tail t i n := by
  exact (tails_shift_summable t ht ht1 i n).le_tsum 0
    (fun l _ => (tails_scale_pos t ht i (n + l)).le)

theorem tails_pos (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (i : Coord) (n : ℕ) :
    0 < tail t i n :=
  lt_of_lt_of_le (tails_scale_pos t ht i n) (tails_base_le t ht ht1 i n)

private theorem depth_le_marker (w : Path) (n : ℕ) : n ≤ marker w n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (marker_strict w (Nat.lt_succ_self n)))

private theorem tailWeight_gap (t : ℝ) (ht : 0 < t) (j m x g : ℕ)
    (hm : 0 < m) (hx : m + g = x) (hg : m ≤ g) :
    tailWeight t j x ≤ (tailWeight t j m * (2 : ℝ) ^ j) * tailWeight t j g := by
  have hmg : g ≤ m * g := Nat.le_mul_of_pos_left g hm
  have hfac : x ≤ m * (2 * g) := by
    rw [← mul_assoc, mul_comm m 2, mul_assoc]
    omega
  have hr : (x : ℝ) ≤ (m : ℝ) * (2 * (g : ℝ)) := by exact_mod_cast hfac
  have hpow : t ^ x = t ^ m * t ^ g := by rw [← pow_add, hx]
  unfold tailWeight
  calc
    _ ≤ ((m : ℝ) * (2 * (g : ℝ))) ^ j * t ^ x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr j) (by positivity)
    _ = _ := by rw [hpow, mul_pow, mul_pow]; ring

private theorem tails_remainder_le (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (i : Coord) (n : ℕ) :
    (∑' l : ℕ, scale t i (n + (l + 1))) ≤
      (scale t i n * (2 : ℝ) ^ i.2) * ∑' k : ℕ, tailWeight t i.2 (k + n) := by
  let e (l : ℕ) := marker i.1 (n + (l + 1)) - marker i.1 n - n
  have hgap (l : ℕ) :
      marker i.1 n + (e l + n) = marker i.1 (n + (l + 1)) ∧
      marker i.1 n ≤ e l + n := by
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    have hd : 2 * marker i.1 n ≤ marker i.1 (n + (l + 1)) :=
      le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 2 ^ n + 1 by omega))
        (le_trans (marker_growth i.1 n) ((marker_strict i.1).monotone (by omega)))
    have hn := depth_le_marker i.1 n
    unfold e
    omega
  have he : Function.Injective e := by
    intro l r hlr
    have hx : marker i.1 (n + (l + 1)) = marker i.1 (n + (r + 1)) := by
      rw [← (hgap l).1, ← (hgap r).1, hlr]
    have := (marker_strict i.1).injective hx
    omega
  have hf : Summable (fun l : ℕ => scale t i (n + (l + 1))) :=
    (summable_nat_add_iff 1).2 (tails_shift_summable t ht ht1 i n)
  have hg : Summable (fun k : ℕ => tailWeight t i.2 (k + n)) :=
    (summable_nat_add_iff n).2 (tailWeight_summable t ht ht1 i.2)
  rw [← hg.tsum_mul_left (scale t i n * (2 : ℝ) ^ i.2)]
  refine Summable.tsum_le_tsum_of_inj e he ?_ ?_ hf (hg.mul_left _)
  · intro k _
    have hs := tails_scale_pos t ht i n
    unfold tailWeight
    positivity
  · intro l
    exact tailWeight_gap t ht i.2 _ _ _ (marker_pos i.1 n) (hgap l).1 (hgap l).2

theorem tails_E02 : E02 := by
  intro t ht ht1 i
  refine ⟨(summable_nat_add_iff 1).2 (tails_scale_summable t ht ht1 i), ?_⟩
  have hu : Tendsto (fun n : ℕ =>
      1 + (2 : ℝ) ^ i.2 * ∑' k : ℕ, tailWeight t i.2 (k + n)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_sum_nat_add (tailWeight t i.2)).const_mul ((2 : ℝ) ^ i.2)).const_add (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact (one_le_div (tails_scale_pos t ht i n)).mpr (tails_base_le t ht ht1 i n)
  · intro n
    apply (div_le_iff₀ (tails_scale_pos t ht i n)).mpr
    unfold tail
    rw [(tails_shift_summable t ht ht1 i n).tsum_eq_zero_add, Nat.add_zero]
    exact le_trans (add_le_add (le_refl (scale t i n))
      (tails_remainder_le t ht ht1 i n)) (le_of_eq (by ring))

private theorem tails_power_le (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (a : Path) (n k : ℕ) (q : ℝ) (hq : 0 < q) (hk : q ≤ (k : ℝ)) :
    (t ^ marker a n) ^ k ≤ (tail t (a,0) n) ^ q := by
  have hl : t ^ marker a n ≤ tail t (a,0) n := by
    simpa only [scale, pow_zero, one_mul] using tails_base_le t ht ht1 (a,0) n
  calc
    (t ^ marker a n) ^ k = (t ^ marker a n) ^ (k : ℝ) :=
      (Real.rpow_natCast (t ^ marker a n) k).symm
    _ ≤ (t ^ marker a n) ^ q := Real.rpow_le_rpow_of_exponent_ge
      (pow_pos ht _) (pow_le_one₀ ht.le ht1.le) hk
    _ ≤ _ := Real.rpow_le_rpow (pow_pos ht _).le hl hq.le

private theorem tails_depth_lt_pow (n : ℕ) : n < (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem tails_E03 : E03 := by
  intro t ht ht1 a b hab q hq
  obtain ⟨N, hN⟩ := before_eventually hab
  obtain ⟨k, hk⟩ := exists_nat_gt q
  have hlim : Tendsto (fun n : ℕ => 2 * t ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    exact div_nonneg (tails_pos t ht ht1 (b,0) n).le
      (Real.rpow_pos_of_pos (tails_pos t ht ht1 (a,0) n) q).le
  · have hb := (tails_E02 t ht ht1 (b,0)).2.eventually (gt_mem_nhds (one_lt_two : (1 : ℝ) < 2))
    filter_upwards [hb, eventually_ge_atTop N, eventually_ge_atTop k] with n hn hnN hnk
    have hratio : tail t (b,0) n / t ^ marker b n < 2 := by
      change tail t (b,0) n / scale t (b,0) n < 2 at hn
      simpa only [scale, pow_zero, one_mul] using hn
    have hexp : n + marker a n * k ≤ marker b n := by
      have hk2 : k ≤ 2 ^ n := hnk.trans (tails_depth_lt_pow n).le
      have hd := Nat.mul_le_mul_right (marker a n) hk2
      have hs := hN n hnN
      rw [add_mul, one_mul] at hs
      rw [mul_comm (marker a n) k]
      have := depth_le_marker a n
      omega
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (tails_pos t ht ht1 (a,0) n) q)).mpr
    calc
      _ ≤ 2 * t ^ marker b n := ((div_lt_iff₀ (by positivity)).mp hratio).le
      _ ≤ 2 * t ^ (n + marker a n * k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le ht1.le hexp) (by norm_num)
      _ = 2 * t ^ n * (t ^ marker a n) ^ k := by rw [pow_add, pow_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tails_power_le t ht ht1 a n k q hq hk.le)
        (by positivity)

theorem tails_log_error (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (w : Path) :
    Tendsto (fun n => Real.log (tail t (w,0) n) / Real.log t - (marker w n : ℝ))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n => Real.log (tail t (w,0) n / scale t (w,0) n) / Real.log t)
      atTop (𝓝 0) := by
    simpa only [Real.log_one, zero_div] using
      (((tails_E02 t ht ht1 (w,0)).2.log one_ne_zero).div_const (Real.log t))
  apply h.congr'
  filter_upwards with n
  rw [Real.log_div (tails_pos t ht ht1 (w,0) n).ne' (tails_scale_pos t ht (w,0) n).ne']
  simp only [scale, pow_zero, one_mul, Real.log_pow]
  have hlog := (Real.log_neg ht ht1).ne
  field_simp <;> ring

theorem tails_rounding (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (w : Path) :
    ∀ᶠ n in atTop,
      |Real.log (tail t (w,0) n) / Real.log t - (marker w n : ℝ)| < 1 / 2 := by
  simpa only [Real.dist_eq, sub_zero] using
    (Metric.tendsto_nhds.mp (tails_log_error t ht ht1 w) (1 / 2) (by norm_num))

end
end FRONTIER10C
