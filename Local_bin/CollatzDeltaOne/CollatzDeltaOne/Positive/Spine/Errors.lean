import Mathlib

namespace CollatzDeltaOne.Positive

open Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def cost (L : ℝ) (n : ℕ) : ℝ :=
  9 * 3^32 * ((n : ℝ) + 1) *
    (L / (3 * ((n / 80 : ℕ) : ℝ)^3) + (199/200 : ℝ)^(n / 80 + 1))

-- This polynomial majorant avoids any change of index in the geometric series.
private theorem geometric_cube (m : ℕ) :
    (m : ℝ)^3 * (199/200 : ℝ)^(m+1) ≤ 1000^3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ]
    by_cases hm : m < 1000
    · have hsmall : (m : ℝ) + 1 ≤ 1000 := by
        exact_mod_cast (show m + 1 ≤ 1000 by omega)
      have hq : (199/200 : ℝ)^(m.succ + 1) ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀
          (by norm_num : (0 : ℝ) ≤ 199/200) (by norm_num : (199/200 : ℝ) ≤ 1) (m.succ + 1)
      calc
        _ ≤ ((m : ℝ) + 1)^3 := mul_le_of_le_one_right (by positivity) hq
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall 3
    · have hlarge : (1000 : ℝ) ≤ m := by
        exact_mod_cast (show 1000 ≤ m by omega)
      have hs : ((m : ℝ) + 1)^3 * (199/200 : ℝ) ≤ (m : ℝ)^3 := by
        calc
          _ ≤ (1001/1000 * (m : ℝ))^3 * (199/200 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith only [hlarge]) 3) (by norm_num)
          _ = ((1001/1000 : ℝ)^3 * (199/200 : ℝ)) * (m : ℝ)^3 := by rw [mul_pow]; ac_rfl
          _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
      calc
        _ = (((m : ℝ) + 1)^3 * (199/200 : ℝ)) * (199/200 : ℝ)^(m+1) := by
          rw [pow_succ (199/200 : ℝ) m.succ,
            mul_comm ((199/200 : ℝ)^m.succ) (199/200), ← mul_assoc]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans ih

private theorem bracket_bound (L : ℝ) (m : ℕ) (hm : 0 < (m : ℝ)) :
    |L / (3 * (m : ℝ)^3) + (199/200 : ℝ)^(m+1)| * (m : ℝ)^3 ≤
      |L| + 1000^3 := by
  calc
    _ ≤ (|L / (3 * (m : ℝ)^3)| + |(199/200 : ℝ)^(m+1)|) * (m : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = |L| / 3 + (m : ℝ)^3 * (199/200 : ℝ)^(m+1) := by
      rw [abs_div, abs_of_pos (show 0 < 3 * (m : ℝ)^3 by positivity),
        abs_of_pos (show 0 < (199/200 : ℝ)^(m+1) by positivity)]
      field_simp
      <;> ring
    _ ≤ _ := add_le_add (by linarith only [abs_nonneg L]) (geometric_cube m)

private theorem scaled_bound (L : ℝ) (n m : ℕ) (hn : 0 < (n : ℝ))
    (hm : 0 < (m : ℝ)) (h : (n : ℝ) + 1 ≤ 160 * (m : ℝ)) :
    |9 * 3^32 * ((n : ℝ) + 1) *
      (L / (3 * (m : ℝ)^3) + (199/200 : ℝ)^(m+1))| ≤
      (9 * 3^32 * 160^3 * (|L| + 1000^3)) * (1 / (n : ℝ)^2) := by
  have hp : ((n : ℝ) + 1) * (n : ℝ)^2 ≤ 160^3 * (m : ℝ)^3 := by
    calc
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1)^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn.le (le_add_of_nonneg_right zero_le_one) 2) (by positivity)
      _ = ((n : ℝ) + 1)^3 := by ring
      _ ≤ (160 * (m : ℝ))^3 := pow_le_pow_left₀ (by positivity) h 3
      _ = _ := mul_pow _ _ _
  let b := |L / (3 * (m : ℝ)^3) + (199/200 : ℝ)^(m+1)|
  rw [abs_mul, abs_of_pos (show 0 < 9 * 3^32 * ((n : ℝ) + 1) by positivity),
    ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ = 9 * 3^32 * b * (((n : ℝ) + 1) * (n : ℝ)^2) := by unfold b; ac_rfl
    _ ≤ 9 * 3^32 * b * (160^3 * (m : ℝ)^3) :=
      mul_le_mul_of_nonneg_left hp (by unfold b; positivity)
    _ = 9 * 3^32 * 160^3 * (b * (m : ℝ)^3) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (bracket_bound L m hm) (by positivity)

theorem cost_summable (L : ℝ) : Summable (cost L) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually_nat
    (hs.mul_left (9 * 3^32 * 160^3 * (|L| + 1000^3))) ?_
  filter_upwards [eventually_ge_atTop (80 : ℕ)] with n hn
  rw [Real.norm_eq_abs]
  exact scaled_bound L n (n / 80)
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : (0:ℕ) < 80) hn))
    (by exact_mod_cast (show 0 < n / 80 by omega))
    (by exact_mod_cast (show n + 1 ≤ 160 * (n / 80) by omega))

end CollatzDeltaOne.Positive
