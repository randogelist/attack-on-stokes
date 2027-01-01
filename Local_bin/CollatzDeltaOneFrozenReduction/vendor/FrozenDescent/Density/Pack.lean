/- Adapted from Level.Descent.Density.Pack by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Stock

/-! Evaluate a truncated Pascal recurrence as a single natural number.
In base B the coefficient of B^j counts the surviving words with j ones. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival

def cut (p q n : ℕ) := p * n / q + 1

def pack (p q B : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let M := B ^ cut p q (n + 1)
    (pack p q B n * (1 + B) / M) * M

variable {p q n B : ℕ}

private theorem split_sum (hq : 0 < q) (n B : ℕ) :
    (∑ x ∈ ballot p q n, B ^ oddCount x n) * (1 + B) =
      (∑ x ∈ ballot p q (n + 1), B ^ oddCount x (n + 1)) +
      ∑ x ∈ ballot p q n, ((if oddCount x n < cut p q (n + 1) then B ^ oddCount x n else 0) +
        (if oddCount x n + 1 < cut p q (n + 1) then B ^ (oddCount x n + 1) else 0)) := by
  rw [branches p q n (fun j => B ^ j), ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hd (j : ℕ) : p * (n + 1) < q * j ↔ ¬ j < cut p q (n + 1) := by
    rw [cut, not_lt, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hq, mul_comm j]
  simp only [hd]
  rw [mul_add, mul_one, ← pow_succ]
  split_ifs <;> omega

private theorem tail_small (hb : 2 ^ (n + 1) < B) :
    (∑ x ∈ ballot p q n, ((if oddCount x n < cut p q (n + 1) then B ^ oddCount x n else 0) +
        (if oddCount x n + 1 < cut p q (n + 1) then B ^ (oddCount x n + 1) else 0))) <
      B ^ cut p q (n + 1) := by
  have hb0 : 0 < B := (Nat.zero_le _).trans_lt hb
  let k := p * (n + 1) / q
  have small (j : ℕ) : (if j < cut p q (n + 1) then B ^ j else 0) ≤ B ^ k := by
    split
    · exact Nat.pow_le_pow_right hb0 (Nat.le_of_lt_succ ‹_›)
    · omega
  have hs : (ballot p q n).card ≤ 2 ^ n :=
    (card_filter_le _ _).trans_eq (card_range _)
  calc
    _ ≤ ∑ _x ∈ ballot p q n, (B ^ k + B ^ k) :=
      sum_le_sum fun _ _ => Nat.add_le_add (small _) (small _)
    _ = (ballot p q n).card * 2 * B ^ k := by simp [two_mul, mul_assoc]
    _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right
      (by rw [pow_succ] at hb; omega) (pow_pos hb0 _)
    _ = _ := (pow_succ' B k).symm

theorem pack_eq (hq : 0 < q) (hb : 2 ^ n < B) :
    pack p q B n = ∑ x ∈ ballot p q n, B ^ oddCount x n := by
  induction n with
  | zero =>
    have h : Above p q 0 0 := by intro j hj hn; omega
    simp [pack, ballot, filter_singleton, h, oddCount]
  | succ n ih =>
    have hl : 2 ^ n < B := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)) hb
    rw [pack, ih hl, split_sum hq]
    have dv : B ^ cut p q (n + 1) ∣ ∑ x ∈ ballot p q (n + 1), B ^ oddCount x (n + 1) := by
      refine dvd_sum fun x hx => pow_dvd_pow B ?_
      rw [cut, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hq, Nat.mul_comm _ q]
      exact (mem_filter.mp hx).2 _ (by omega) le_rfl
    obtain ⟨a, ha⟩ := dv
    rw [ha, Nat.mul_add_div (pow_pos ((Nat.zero_le _).trans_lt hb) _),
      Nat.div_eq_of_lt (tail_small hb), add_zero, mul_comm]

end CollatzLocal.Descent
end
