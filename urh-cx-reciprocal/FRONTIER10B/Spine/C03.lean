import Mathlib

/-! C03. Exact integer evaluation of a known empty gap in a signed word
prefix. The input w is the sum of the signed digits across rows and c is
the nonnegative pole correction at the same precision. -/
set_option autoImplicit false
namespace FRONTIER10B.C03
open Finset

/-- Clip the Euclidean quotient to the interval [0, len]. -/
def crossing (a c : ℤ) (len : ℕ) : ℕ := min len (a / c).toNat

/-- Only one integer division depends on the signed starting value. -/
def gapArea (a c : ℤ) (len : ℕ) : ℤ :=
  if c = 0 then (len : ℤ) * |a| else
    let r : ℤ := crossing a c len
    (2*r - len) * a + c * ((len : ℤ) * ((len : ℤ)+1) / 2 - r * (r+1))

private theorem sum_steps (n : ℕ) :
    (∑ j ∈ range n, ((j : ℤ) + 1)) = (n : ℤ) * ((n : ℤ)+1) / 2 := by
  have ht : 2 * (∑ j ∈ range n, ((j : ℤ) + 1)) = (n : ℤ) * ((n : ℤ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  omega

private theorem sum_line (a c : ℤ) (n : ℕ) :
    (∑ j ∈ range n, (a - c * ((j : ℤ) + 1))) =
      (n : ℤ) * a - c * ((n : ℤ) * ((n : ℤ)+1) / 2) := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_steps]

private theorem twice_line (a c : ℤ) (n : ℕ) :
    2 * (∑ j ∈ range n, (a - c * ((j : ℤ) + 1))) =
      2 * (n : ℤ) * a - c * (n : ℤ) * ((n : ℤ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private theorem split_sign (a c : ℤ) (hc : 0 < c) (len j : ℕ) (hj : j < len) :
    |a - c * ((j : ℤ)+1)| =
      (if j < crossing a c len then 2 * (a - c * ((j : ℤ)+1)) else 0)
        - (a - c * ((j : ℤ)+1)) := by
  unfold crossing
  split_ifs with h
  · have hq : (j : ℤ) + 1 ≤ a / c := by omega
    have hpos : 0 ≤ a - c * ((j : ℤ)+1) := by
      rw [sub_nonneg, mul_comm c]
      exact (Int.le_ediv_iff_mul_le hc).mp hq
    rw [abs_of_nonneg hpos]
    ring
  · have hq : a / c < (j : ℤ) + 1 := by omega
    have hneg : a - c * ((j : ℤ)+1) ≤ 0 := by
      rw [sub_nonpos, mul_comm c]
      exact ((Int.ediv_lt_iff_lt_mul hc).mp hq).le
    rw [abs_of_nonpos hneg]
    ring

/-- Closed form including zero correction, negative initial balance, and
a crossing at either end of the gap. -/
theorem sum_abs (a c : ℤ) (hc : 0 ≤ c) (len : ℕ) :
    (∑ j ∈ range len, |a - c * ((j : ℤ)+1)|) = gapArea a c len := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    simp [gapArea]
  have hcut : (range len).filter (fun j => j < crossing a c len) =
      range (crossing a c len) := by
    have hle : crossing a c len ≤ len := min_le_left len (a / c).toNat
    apply Finset.ext
    intro j
    constructor
    · intro hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro hj
      have hlt : j < crossing a c len := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le hle), hlt⟩
  calc
    _ = ∑ j ∈ range len,
          ((if j < crossing a c len then 2 * (a - c * ((j : ℤ)+1)) else 0)
            - (a - c * ((j : ℤ)+1))) := by
      exact sum_congr rfl fun j hj => split_sign a c hp len j (mem_range.mp hj)
    _ = gapArea a c len := by
      rw [sum_sub_distrib, ← sum_filter, hcut, ← mul_sum, twice_line, sum_line]
      simp only [gapArea, if_neg hp.ne']
      ring

def balance (w : ℕ → ℤ) (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => balance w c j + w (j+1) - c

def score (w : ℕ → ℤ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range n, |balance w c (j+1)|

def EmptyGap (w : ℕ → ℤ) (i len : ℕ) : Prop :=
  ∀ j, j < len → w (i+j+1) = 0

theorem balance_gap {w : ℕ → ℤ} {i len : ℕ} (h : EmptyGap w i len) (c : ℤ)
    (j : ℕ) (hj : j ≤ len) :
    balance w c (i+j) = balance w c i - c * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    change balance w c (i+j+1) = balance w c i - c * ((j+1 : ℕ) : ℤ)
    rw [balance, h j hj, ih (by omega), Nat.cast_succ]
    ring

/-- A known empty gap can be replaced by one area update. -/
theorem score_gap {w : ℕ → ℤ} {i len : ℕ} (h : EmptyGap w i len)
    {c : ℤ} (hc : 0 ≤ c) :
    score w c (i+len) = score w c i + gapArea (balance w c i) c len := by
  unfold score
  rw [sum_range_add, ← sum_abs _ _ hc]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_assoc, balance_gap h c (j+1) (mem_range.mp hj), Nat.cast_succ]

/-- Add the first event following a gap without losing its contribution. -/
theorem score_event {w : ℕ → ℤ} {i len : ℕ} (h : EmptyGap w i len)
    {c : ℤ} (hc : 0 ≤ c) :
    score w c (i+len+1) = score w c i + gapArea (balance w c i) c len +
      |balance w c i - c * len + w (i+len+1) - c| := by
  have hs : score w c (i+len+1) = score w c (i+len) + |balance w c (i+len+1)| := by
    unfold score
    rw [sum_range_succ]
  rw [hs, score_gap h hc, balance, balance_gap h c len le_rfl]

example : gapArea 8 3 5 = 19 := by decide
example : gapArea (-2) 3 4 = 38 := by decide
example : gapArea (-2) 0 4 = 8 := by decide

end FRONTIER10B.C03
