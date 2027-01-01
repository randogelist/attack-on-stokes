/- Adapted from Level.Descent.Density.Stock by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Bits

/-! A positive capital pays for every admissible starting length at once. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

def weight (p q n j : ℕ) := q * j + p - p * n

def stock (p q n : ℕ) := ∑ x ∈ ballot p q n, weight p q n (oddCount x n)

variable {p q n : ℕ}

theorem on_line {x : ℕ} (hx : x ∈ ballot p q n) : p * n ≤ q * oddCount x n := by
  by_cases h : n = 0
  · simp [h]
  · exact ((mem_filter.mp hx).2 _ (by omega) le_rfl).le

theorem pay (hd : q ≤ 2 * p) (n : ℕ) :
    stock p q (n + 1) + (2 * p - q) * (ballot p q n).card ≤ 2 * stock p q n := by
  rw [stock, branches, stock, mul_sum, show (2 * p - q) * (ballot p q n).card =
      ∑ _x ∈ ballot p q n, (2 * p - q) by simp [mul_comm],
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have := on_line hx
  simp only [weight, Nat.mul_succ]
  split_ifs <;> omega

noncomputable def price (p q n : ℕ) : ℝ :=
  2 * stock p q n / ((↑(2 * p - q) : ℝ) * 2 ^ n)

theorem price_nonneg (p q n : ℕ) : 0 ≤ price p q n := by unfold price; positivity

theorem drop (hd : q < 2 * p) (n : ℕ) :
    (↑(ballot p q n).card : ℝ) / 2 ^ n + price p q (n + 1) ≤ price p q n := by
  have hp : 0 < (↑(2 * p - q) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hh : (stock p q (n + 1) : ℝ) + (↑(2 * p - q) : ℝ) * (ballot p q n).card ≤
      2 * stock p q n := by exact_mod_cast pay hd.le n
  rw [price, price, pow_succ]
  field_simp
  linarith

theorem ballot_sum (hd : q < 2 * p) (n u : ℕ) :
    ∑ m ∈ Ico n u, (↑(ballot p q m).card : ℝ) / 2 ^ m ≤ price p q n := by
  rcases le_total n u with hn | hn
  · calc
      _ ≤ ∑ m ∈ Ico n u, (price p q m - price p q (m + 1)) :=
        sum_le_sum fun i _ => le_sub_iff_add_le.mpr (drop hd i)
      _ = price p q n - price p q u := by
        rw [sum_Ico_eq_sub _ hn, sum_range_sub', sum_range_sub']
        ring
      _ ≤ _ := sub_le_self _ (price_nonneg ..)
  · simpa [Ico_eq_empty_of_le hn] using price_nonneg p q n

end CollatzLocal.Descent
end
