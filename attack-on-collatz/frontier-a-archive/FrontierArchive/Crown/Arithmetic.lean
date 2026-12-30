import FrontierArchive.Imports

/-!
# Shortcut Collatz arithmetic

This file supplies the actual arithmetic map used by the finite counting
framework.  It makes no density or termination assumption.
-/

namespace CollatzHalfHeight

/-- The shortcut Collatz map: one division by two at every step. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Forward iteration of `shortcut`, with the time argument first. -/
def iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => shortcut (iter t n)

@[simp] theorem iter_zero (n : ℕ) : iter 0 n = n := rfl

@[simp] theorem iter_succ (t n : ℕ) :
    iter (t + 1) n = shortcut (iter t n) := rfl

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split_ifs <;> omega

theorem iter_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < iter t n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
      simpa only [iter_succ] using shortcut_pos ih

theorem iter_add (s t n : ℕ) :
    iter (s + t) n = iter t (iter s n) := by
  induction t with
  | zero => simp only [Nat.add_zero, iter_zero]
  | succ t ih =>
      simpa only [Nat.add_succ, iter_succ] using congrArg shortcut ih

/-- Every natural number has its even shortcut predecessor. -/
@[simp] theorem shortcut_double (m : ℕ) : shortcut (2 * m) = m := by
  unfold shortcut
  split_ifs <;> omega

/-- The residue condition makes the odd predecessor a positive integer. -/
theorem odd_predecessor_pos {m : ℕ} (hm : m % 3 = 2) :
    0 < (2 * m - 1) / 3 := by
  omega

theorem odd_predecessor_odd {m : ℕ} (hm : m % 3 = 2) :
    ((2 * m - 1) / 3) % 2 = 1 := by
  omega

/-- The odd predecessor exists exactly on the target residue `2 mod 3`. -/
theorem shortcut_odd_predecessor {m : ℕ} (hm : m % 3 = 2) :
    shortcut ((2 * m - 1) / 3) = m := by
  have hp : ((2 * m - 1) / 3) % 2 ≠ 0 := by
    have hodd := odd_predecessor_odd hm
    omega
  unfold shortcut
  rw [if_neg hp]
  omega

/-- Complete classification of positive shortcut predecessors. -/
theorem shortcut_preimage_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    shortcut n = m ↔
      n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
  constructor
  · intro hnm
    by_cases hparity : n % 2 = 0
    · left
      have hdiv : n / 2 = m := by
        simpa only [shortcut, if_pos hparity] using hnm
      omega
    · right
      have hodd : n % 2 = 1 := by omega
      have hdiv : (3 * n + 1) / 2 = m := by
        simpa only [shortcut, if_neg hparity] using hnm
      have hlinear : 3 * n + 1 = 2 * m := by omega
      constructor <;> omega
  · intro h
    rcases h with h | ⟨hm3, h⟩
    · rw [h]
      exact shortcut_double m
    · rw [h]
      exact shortcut_odd_predecessor hm3

end CollatzHalfHeight
