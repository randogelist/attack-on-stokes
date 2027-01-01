-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Tails

/-! Two fixed tilts for starting a path and extracting the unsigned mass. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {a c : ℝ} {k t b : ℕ} {S : Finset ℕ}

private theorem beats_power (hk : 512 ≤ k) : (k : ℝ) ^ 16 ≤ (3 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show (512 : ℕ) = 32 * 16 by rfl]
    rw [pow_mul (3 / 2 : ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  | succ k hk ih =>
    rw [pow_succ _ k, Nat.cast_succ]
    have h : (512 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ ((k : ℝ) * (513 / 512)) ^ 16 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul ih (by norm_num) (by positivity) (by positivity)

private theorem count_head (ha : 0 < a) (hc : 0 < c) (hb : t ≤ b)
    (hS : S ⊆ range (2 ^ b)) (hr : ((1 + a) / 2) ^ t * (k : ℝ) ^ 16 ≤ c)
    (ht : ∀ x ∈ S, c ≤ a ^ oddCount x t) : (S.card : ℝ) * (k : ℝ) ^ 16 ≤ (2 : ℝ) ^ b := by
  have h : ∑ _x ∈ S, c ≤ ∑ x ∈ range (2 ^ b), a ^ oddCount x t :=
    (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg hS (by intro x _ _; positivity))
  rw [sum_const, nsmul_eq_mul, moment_range a hb] at h
  apply le_of_mul_le_mul_right _ hc
  rw [mul_right_comm _ _ c]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 ^ b))
  apply le_of_eq
  conv_rhs => rw [show b = b - t + t by omega, pow_add, div_pow]
  field_simp

theorem many_odds (big : 2 ^ 40 ≤ k) (hb : 128 * k ≤ b)
    (hS : S ⊆ range (2 ^ b)) (h : ∀ x ∈ S, 72 * k < oddCount x (128 * k)) :
    (S.card : ℝ) * (k : ℝ) ^ 16 ≤ (2 : ℝ) ^ b := by
  refine count_head (a := 5 / 4) (c := (5 / 4) ^ (72 * k)) (by norm_num) (by positivity) hb hS ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (beats_power (k := k) (by omega)) (by positivity)).trans ?_
    rw [pow_mul, pow_mul (5 / 4 : ℝ), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · exact fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).le

theorem few_odds (big : 2 ^ 40 ≤ k) (hb : 4 * k ≤ b)
    (hS : S ⊆ range (2 ^ b)) (h : ∀ x ∈ S, oddCount x (4 * k) < k) :
    (S.card : ℝ) * (k : ℝ) ^ 16 ≤ (2 : ℝ) ^ b := by
  refine count_head (a := 1 / 2) (c := (1 / 2) ^ k) (by norm_num) (by positivity) hb hS ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (beats_power (k := k) (by omega)) (by positivity)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · exact fun x hx => pow_le_pow_of_le_one (by norm_num) (by norm_num) (h x hx).le

end CollatzLocal.Power
end
