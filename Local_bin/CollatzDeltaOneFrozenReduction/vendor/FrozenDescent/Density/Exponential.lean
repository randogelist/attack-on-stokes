/- Adapted from Level.Descent.Density.Exponential by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Stock
public import Mathlib.Algebra.Field.GeomSum

/-! Counting steep prefixes by an exponential weight. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

theorem bit_moment (a : ℝ) (n : ℕ) :
    ∑ x ∈ range (2 ^ n), a ^ oddCount x n = (1 + a) ^ n := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm (2 ^ n), count_step, oddCount]
    change a ^ (oddCount x n + advance x n % 2) + _ = _
    rcases Nat.mod_two_eq_zero_or_one (advance x n) with h|h <;>
      simp only [h, Nat.sub_zero, Nat.sub_self, Nat.add_zero, pow_succ, mul_add, mul_one] <;> ring

variable {p q n : ℕ} {a r : ℝ}

theorem geometric_ballot (hq : 0 < q) (ha : 1 ≤ a) (hr : 0 < r)
    (hc : (1 + a) ^ q ≤ (2 * r) ^ q * a ^ p) (n : ℕ) :
    (↑(ballot p q n).card : ℝ) / 2 ^ n ≤ r ^ n := by
  have ha0 : 0 < a := by linarith
  have ht (x : ℕ) (hx : x ∈ ballot p q n) :
      ((1 + a) / (2 * r)) ^ n ≤ a ^ oddCount x n := by
    apply le_of_pow_le_pow_left₀ (ne_of_gt hq) (by positivity)
    rw [pow_right_comm _ n q]
    rw [pow_right_comm a (oddCount x n) q, div_pow]
    have h : (1 + a) ^ q / (2 * r) ^ q ≤ a ^ p := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hc
    calc
      _ ≤ (a ^ p) ^ n := pow_le_pow_left₀ (by positivity) h n
      _ ≤ (a ^ q) ^ oddCount x n := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ ha (on_line hx)
  have hi : ∑ _x ∈ ballot p q n, ((1 + a) / (2 * r)) ^ n ≤
      ∑ x ∈ range (2 ^ n), a ^ oddCount x n :=
    (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro x _ _; positivity))
  rw [sum_const, nsmul_eq_mul, bit_moment, div_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity), mul_pow, mul_comm _ (2 ^ n * _)] at hi
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact le_of_mul_le_mul_right hi (by positivity)

theorem geometric_cost (hq : 0 < q) (ha : 1 ≤ a) (hr : 0 < r) (hr' : r < 1)
    (hc : (1 + a) ^ q ≤ (2 * r) ^ q * a ^ p) (n u : ℕ) :
    ∑ m ∈ Ico n u, (↑(ballot p q m).card : ℝ) / 2 ^ m ≤ r ^ n / (1 - r) := by
  rcases le_total n u with hn|hn
  · refine (sum_le_sum (fun m (_ : m ∈ Ico n u) => geometric_ballot hq ha hr hc m)).trans ?_
    rw [geom_sum_Ico' (ne_of_lt hr') hn]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  · rw [Ico_eq_empty_of_le hn, sum_empty]
    exact div_nonneg (by positivity) (by linarith)

end CollatzLocal.Descent
end
