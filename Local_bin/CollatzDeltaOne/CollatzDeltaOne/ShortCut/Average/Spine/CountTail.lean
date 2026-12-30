import CollatzUniformPrefixBound.Spine.Block

/-! Exact variance of twice the odd count and its two-sided tail on fair words. -/
namespace CollatzDeltaOne.ShortCut.Average

open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Adding the two possible head bits replaces a deviation x by x-1 and x+1. -/
theorem count_second (n : ℕ) :
    (∑ w : Word n, (2 * (wt w : ℝ) - (n : ℝ))^2) = (2:ℝ)^n * (n:ℝ) := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [CollatzUniformPrefixBound.sum_cons n]
    calc
      _ = ∑ w : Word n,
          (2 * (2 * (wt w : ℝ) - (n : ℝ))^2 + 2 * (1:ℝ)^wt w) := by
        refine sum_congr rfl fun w _ => ?_
        simp only [wt_head, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
          Nat.cast_add, Nat.cast_one, Nat.cast_succ, one_pow]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih, weight_moment n (1:ℝ),
          show (1:ℝ)+1 = 2 by norm_num, Nat.cast_succ, pow_succ]
        ring

/-- Chebyshev's bound, with inclusive tails and the unnormalized counting measure. -/
theorem count_bad (n d : ℕ) (hd : 0 < d) :
    (∑ w : Word n, if n+d ≤ 2*wt w ∨ 2*wt w+d ≤ n then (1:ℝ) else 0) ≤
      (2:ℝ)^n * ((n:ℝ) / (d:ℝ)^2) := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2),
    ← count_second n, sum_mul]
  refine sum_le_sum fun w _ => ?_
  split_ifs with h
  · rw [one_mul]
    rcases h with h | h
    · have hu : (n:ℝ) + d ≤ 2 * (wt w : ℝ) := by exact_mod_cast h
      exact pow_le_pow_left₀ hp.le (by linarith only [hu]) 2
    · have hl : 2 * (wt w : ℝ) + d ≤ (n:ℝ) := by exact_mod_cast h
      calc
        _ ≤ ((n:ℝ) - 2 * (wt w : ℝ))^2 :=
          pow_le_pow_left₀ hp.le (by linarith only [hl]) 2
        _ = _ := by ring
  · rw [zero_mul]
    exact sq_nonneg _

end CollatzDeltaOne.ShortCut.Average
