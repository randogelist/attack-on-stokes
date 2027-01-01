/- Adapted from Level.Descent.Density.Roof by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Cut

/-! Price all the proper suffixes using one period of the upper slope 27/43. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

noncomputable def roof (j : ℕ) : ℝ := 3 ^ (27 * j / 43) / 2 ^ j

def roofNum : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * roofNum n + 2 * 3 ^ (27 * n / 43)

theorem roof_sum (n : ℕ) : (∑ j ∈ range n, roof j) * 2 ^ n = roofNum n := by
  induction n with
  | zero => simp [roofNum]
  | succ n ih =>
    rw [sum_range_succ, pow_succ, roofNum]
    push_cast
    rw [← ih, roof]
    field_simp

theorem roof_period (i : ℕ) : roof (43 + i) = (3 : ℝ) ^ 27 / 2 ^ 43 * roof i := by
  have he : 27 * (43 + i) / 43 = 27 + 27 * i / 43 := by omega
  rw [roof, roof, he, pow_add, pow_add]
  ring

theorem roof_cap (n : ℕ) : ∑ j ∈ range n, roof j ≤ 188 := by
  have single : ∑ j ∈ range 43, roof j + (3 : ℝ) ^ 27 / 2 ^ 43 * 188 ≤ 188 := by
    have hs : (roofNum 43 : ℝ) + 3 ^ 27 * 188 ≤ 188 * 2 ^ 43 := by
      exact_mod_cast (show roofNum 43 + 3 ^ 27 * 188 ≤ 188 * 2 ^ 43 by decide +kernel)
    rw [← roof_sum 43] at hs
    field_simp
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 43 with hn|hn
    · apply le_trans _ (le_trans (le_add_of_nonneg_right (by positivity)) single)
      exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (by
        intro j _ _; unfold roof; positivity)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
      rw [sum_range_add]
      simp only [roof_period, ← mul_sum]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (ih k (by omega))
        (by positivity)) _).trans single

variable {p q x t : ℕ}

theorem Low.mild (h : Low p q x t) (hs : 43 * p ≤ 27 * q) (hq : 0 < q) :
    gain x t ≤ 1 := by
  have h0 := h.left (Nat.zero_le t)
  simp only [Nat.sub_zero, show advance x 0 = x by rfl] at h0
  have hr : 43 * oddCount x t ≤ 27 * t := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_left_comm q, mul_left_comm q 27]
    apply le_trans (Nat.mul_le_mul_left _ h0)
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hs
  rw [gain, div_le_iff₀ (by positivity), one_mul]
  apply le_of_pow_le_pow_left₀ (n := 43) (by decide) (by positivity)
  rw [← pow_mul, mul_comm _ 43, pow_right_comm (2 : ℝ)]
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hr).trans (by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _)

theorem Low.offset (h : Low p q x t) (hs : 43 * p ≤ 27 * q) (hq : 0 < q) :
    (advance x t : ℝ) ≤ gain x t * x + 47 := by
  have hp : ∀ i ≤ t, gain (advance x i) (t - i) ≤ roof (t - i) := by
    intro i hi
    have ha : 43 * oddCount (advance x i) (t - i) ≤ 27 * (t - i) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [mul_left_comm q, mul_left_comm q 27]
      apply le_trans (Nat.mul_le_mul_left _ (h.left hi))
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    have hh : oddCount (advance x i) (t - i) ≤ 27 * (t - i) / 43 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh) (by positivity)
  have hle : gain x t ≤ 1 := by
    exact h.mild hs hq
  have hsum : ∑ j ∈ range t, gain (advance x (t - j)) j ≤ 188 := by
    refine le_trans (sum_le_sum fun j hj => ?_) (roof_cap t)
    have he := hp (t - j) (by omega)
    have := mem_range.mp hj
    rwa [Nat.sub_sub_self this.le] at he
  linarith only [centred x t, hsum, hle]

end CollatzLocal.Descent
end
