/- Adapted from Level.Descent.Density.Remainder by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Split

/-! At a distant finite horizon the remaining mass has a direct binary tail. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzLocal.Rival CollatzLocal.Slide

theorem offset_period (x t c : ℕ) :
    oddCount (2 ^ t * c + x) t = oddCount x t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, count_period _ _ _ le_rfl, ih]

theorem moment_full (a : ℝ) (t c : ℕ) :
    ∑ x ∈ range (2 ^ t * c), a ^ oddCount x t = c * (1 + a) ^ t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul, ← bit_moment a t]
    congr 1
    exact sum_congr rfl fun x _ => by rw [offset_period]

theorem one_cell (F : ℕ → Prop) (t k x : ℕ) :
    cell F t k x ≤ 6 ^ 117000 * (1 / 2) ^ oddCount x t * (2 / scale) / (2 : ℝ) ^ t := by
  have hp : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos
  by_cases h : 117000 ≤ k + oddCount x t
  · rw [cell, exhausted h, mul_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) _) (by positivity))
      (div_nonneg (by norm_num) hp.le)) (by positivity)
  have h1 : rho k x * 3 ^ oddCount x t ≤ 3 ^ 117000 := by
    refine (mul_le_mul_of_nonneg_right (rho_size k x) (by positivity : 0 ≤ (3 : ℝ) ^
      oddCount x t)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : (3 : ℝ) ^ 117000 ≤ 6 ^ 117000 * (1 / 2) ^ oddCount x t := by
    have he : (3 : ℝ) ^ 117000 = 6 ^ 117000 * (1 / 2) ^ 117000 := by
      rw [← mul_pow, show (6 : ℝ) * (1 / 2) = 3 by norm_num]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [cell, flow, gain]
  calc
    _ = (rho k x * 3 ^ oddCount x t) * charge F (k + oddCount x t) (advance x t) / 2 ^ t := by
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hρ := rho_nn k x
      exact (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (charge_bound ..)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (h1.trans hu) (by positivity))

theorem cell_sum (F : ℕ → Prop) (k t : ℕ) :
    ∑ x ∈ range (span t), cell F t k x ≤ 4 * 6 ^ 117000 * (3 / 4 : ℝ) ^ t := by
  refine (sum_le_sum fun x _ => one_cell F t k x).trans_eq ?_
  rw [← sum_div, ← sum_mul, ← mul_sum, span, moment_full]
  push_cast
  have hp : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos
  rw [show (3 / 4 : ℝ) = (1 + 1 / 2) / 2 by norm_num, div_pow]
  field_simp
  <;> ring

theorem residue_cost (F : ℕ → Prop) : remaining F 2340000 ≤ 0.001 := by
  unfold remaining
  refine (sum_le_sum fun k _ => cell_sum F (k + 1) 2340000).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, show (2340000 : ℕ) = 20 * 117000 by decide,
    pow_mul (3 / 4 : ℝ), mul_assoc (4 : ℝ), ← mul_pow]
  have h1 : (6 * ((3 / 4 : ℝ) ^ 20)) ^ 117000 ≤ (1 / 2 : ℝ) ^ 30 :=
    (pow_le_pow_left₀ (by positivity) (by norm_num : 6 * ((3 / 4 : ℝ) ^ 20) ≤ 1 / 2)
       117000).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans
  norm_num

end CollatzLocal.Descent
end
