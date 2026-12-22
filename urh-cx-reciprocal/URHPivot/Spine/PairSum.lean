import URHConditional.main
import Mathlib

/-! A rational estimate on the digit sum, independent of the rounding terms. -/
set_option autoImplicit false

namespace URHConditional.Pivot

private theorem pair_weight (r : ℚ) (hr : 2 ≤ r) (i : ℕ) :
    11 + 2 * (i : ℚ) ≤ 11 * r ^ i := by
  have hr0 : 0 < r := by linarith
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [Nat.cast_succ, pow_succ]
    have hi : (0 : ℚ) ≤ (i : ℚ) := by positivity
    calc
      _ ≤ (11 + 2 * (i : ℚ)) * 2 := by linarith
      _ ≤ 11 * r ^ i * r := mul_le_mul ih hr (by norm_num) (by positivity)
      _ = _ := by ring

private theorem pair_term (m i : ℕ) (r : ℚ) (hr : 2 ≤ r)
    (x : ℚ) (hx : |x| ≤ 2 * (m : ℚ)^4 * r) :
    (11 + 2 * (i : ℚ)) * |x / r^(6+i)| ≤
      22 * (m : ℚ)^4 * (1 / (r-1) - 1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp : r * (r-1) ≤ r^5 := by
    calc
      _ ≤ r * r := mul_le_mul_of_nonneg_left (by linarith) hr0.le
      _ = r^2 := by ring
      _ ≤ r^5 := pow_le_pow_right₀ (by linarith : 1 ≤ r) (by norm_num)
  rw [abs_div, abs_of_pos (pow_pos hr0 (6+i))]
  calc
    _ ≤ (11 * r^i) * (2 * (m : ℚ)^4 * r / r^(6+i)) := by
      exact mul_le_mul (pair_weight r hr i)
        (div_le_div_of_nonneg_right hx (by positivity)) (by positivity) (by positivity)
    _ = 22 * (m : ℚ)^4 * (1 / r^5) := by
      rw [pow_add]
      field_simp [hr0.ne'] <;> ring
    _ ≤ 22 * (m : ℚ)^4 * (1 / (r * (r-1))) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hr0 hr1) hp)
        (by positivity)
    _ = 22 * (m : ℚ)^4 * (1 / (r-1) - 1 / r) := by
      have hgap : 1 / (r * (r-1)) = 1 / (r-1) - 1 / r := by
        field_simp [hr0.ne', hr1.ne'] <;> ring
      rw [hgap]

private theorem pair_telescope (m : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ Finset.Icc 2 m, (1 / ((r : ℚ)-1) - 1 / (r : ℚ))) =
      1 - 1 / (m : ℚ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 2 (2 : ℕ) = {2} := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    norm_num [hset]
  | succ m hm ih =>
    have hset : Finset.Icc 2 (m+1) = insert (m+1) (Finset.Icc 2 m) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : m + 1 ∉ Finset.Icc 2 m := by
      intro h
      have hle := (Finset.mem_Icc.mp h).2
      omega
    rw [hset, Finset.sum_insert hmem, ih]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] <;> ring

theorem pair_sum (c : Code) (m i : ℕ) (hm : 2 ≤ m)
    (size : ∀ r : ℕ, 2 ≤ r → r ≤ m → |c.digit m r| ≤ 2 * (m : ℤ)^4 * (r : ℤ)) :
    (11 + 2 * (i : ℚ)) *
        |∑ r ∈ Finset.Icc 2 m, (c.digit m r : ℚ) / (r : ℚ)^(6+i)| ≤
      22 * (m : ℚ)^4 := by
  calc
    _ ≤ (11 + 2 * (i : ℚ)) *
        ∑ r ∈ Finset.Icc 2 m, |(c.digit m r : ℚ) / (r : ℚ)^(6+i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 22 * (m : ℚ)^4 *
        ∑ r ∈ Finset.Icc 2 m, (1 / ((r : ℚ)-1) - 1 / (r : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
      apply pair_term m i (r : ℚ) (by exact_mod_cast hl)
      exact_mod_cast size r hl hu
    _ ≤ 22 * (m : ℚ)^4 := by
      rw [pair_telescope m hm]
      calc
        _ ≤ 22 * (m : ℚ)^4 * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ = _ := mul_one _

#print axioms pair_sum

end URHConditional.Pivot
