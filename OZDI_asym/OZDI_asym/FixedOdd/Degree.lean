import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A degree cutoff for comparing a power of the derivative order with the pole term. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

def degreeCap (n : ℕ) : ℕ := n - ⌈2 * (n : ℝ) / Real.log (n : ℝ)⌉₊

def scale (n : ℕ) : ℝ := (n.factorial : ℝ) / 2 ^ (n + 1)

private theorem log_order_lower (n : ℕ) (hn : 20 ≤ n) : 2 ≤ Real.log (n : ℝ) := by
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2 : ℝ) ^ 4) := by
      rw [Real.log_pow]
      norm_num
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)

private theorem two_pow_le_exp_order (n : ℕ) (hn : 20 ≤ n) :
    (2 : ℝ) ^ (n + 2) ≤ Real.exp (n : ℝ) := by
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  apply (Real.log_le_iff_le_exp (show 0 < (2 : ℝ) ^ (n + 2) by positivity)).mp
  rw [Real.log_pow]
  calc
    ((n + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((n + 2 : ℕ) : ℝ) * (3 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ ≤ (n : ℝ) := by
      push_cast
      linarith

private theorem degree_exp_bound (n : ℕ) (hn : 20 ≤ n) :
    (n : ℝ) ^ degreeCap n * Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_order_lower n hn
  have hl0 : 0 < Real.log (n : ℝ) := by linarith
  let k := ⌈2 * (n : ℝ) / Real.log (n : ℝ)⌉₊
  have hk : k ≤ n := by
    unfold k
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hl0).mpr
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hl hn0.le
  have hsum : degreeCap n + k = n := Nat.sub_add_cancel hk
  have he : Real.exp (2 * (n : ℝ)) ≤ (n : ℝ) ^ k := by
    apply (Real.le_log_iff_exp_le (pow_pos hn0 k)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hl0).mp (Nat.le_ceil (2 * (n : ℝ) / Real.log (n : ℝ)))
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (n : ℝ))
  calc
    (n : ℝ) ^ degreeCap n * Real.exp (n : ℝ) * Real.exp (n : ℝ)
        = (n : ℝ) ^ degreeCap n * Real.exp (2 * (n : ℝ)) := by
            rw [two_mul, Real.exp_add, mul_assoc]
    _ ≤ (n : ℝ) ^ degreeCap n * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left he (pow_pos hn0 _).le
    _ = (n : ℝ) ^ n := by rw [← pow_add, hsum]
    _ ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
      (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n)
    _ = (n.factorial : ℝ) * Real.exp (n : ℝ) := mul_comm _ _

theorem degree_growth (n : ℕ) (hn : 20 ≤ n) :
    (n : ℝ) ^ degreeCap n ≤ (99 / 100 : ℝ) * scale n := by
  have hm : (n : ℝ) ^ degreeCap n * 2 ^ (n + 2) ≤ (n.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left (two_pow_le_exp_order n hn)
      (show 0 ≤ (n : ℝ) ^ degreeCap n by positivity)).trans (degree_exp_bound n hn)
  unfold scale
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < (2 : ℝ) ^ (n + 1) by positivity)).mpr
  calc
    (n : ℝ) ^ degreeCap n * 2 ^ (n + 1)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ degreeCap n * 2 ^ (n + 2)) := by
            rw [pow_succ (2 : ℝ) (n + 1)]
            ring
    _ ≤ (1 / 2 : ℝ) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ (99 / 100 : ℝ) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end Secondgen.Admission.FixedOdd

end
