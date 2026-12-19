import PreLean.Spine.Admission.PAHVRLeading
import Mathlib.Analysis.Complex.Exponential

/-!
# Binomial weights on the GP support

On the moving tail the weights stay bounded by exp 1. After division by
2^N only the atom at index zero can persist.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private theorem binomial_tail_bound {N n : ℕ} (h : N ≤ n) :
    (1 + point n) ^ N ≤ Real.exp 1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ Real.exp (point n) ^ N := by
      apply pow_le_pow_left₀ (add_nonneg zero_le_one (point_mem n).1)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((N : ℝ) * point n) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp, point, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
      calc
        (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
        _ ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        _ ≤ ((n : ℝ) + 1) ^ 2 := by
          rw [pow_two]
          exact le_mul_of_one_le_left (zero_le_one.trans hn) hn

/-- The moving tail vanishes even before normalizing the binomial sum. -/
theorem ahvrBinomial_tail (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖)) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, if n < N then (0 : ℂ)
      else b n * ((1 + point n : ℝ) : ℂ) ^ N) atTop (𝓝 0) := by
  let f (N n : ℕ) := if n < N then (0 : ℂ) else b n * ((1 + point n : ℝ) : ℂ) ^ N
  have ht : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
      (hb.mul_right (Real.exp 1)) ?_ ?_
    · intro n
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop n] with N hN
      simp only [f, if_pos hN]
    · refine Eventually.of_forall fun N n => ?_
      unfold f
      split_ifs with h
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      · rw [norm_mul, norm_pow, Complex.norm_of_nonneg (add_nonneg zero_le_one (point_mem n).1)]
        exact mul_le_mul_of_nonneg_left (binomial_tail_bound (le_of_not_gt h)) (norm_nonneg _)
  simpa only [tsum_zero] using ht

/-- Removing the atom at point 1 makes the normalized binomial sum tend to zero. -/
theorem ahvrBinomial_scaled (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖)) (h0 : b 0 = 0) :
    Tendsto (fun N : ℕ => (∑' n : ℕ, b n * ((1 + point n : ℝ) : ℂ) ^ N) / (2 : ℂ) ^ N)
      atTop (𝓝 0) := by
  have hx (n : ℕ) : 0 < 1 + point n :=
    add_pos_of_pos_of_nonneg zero_lt_one (point_mem n).1
  have ha : StrictAnti (fun n => 1 + point n) := fun _ _ h =>
    add_lt_add_of_le_of_lt le_rfl (point_strictAnti h)
  have he : ((1 + point 0 : ℝ) : ℂ) = 2 := by norm_num [point]
  have ht := gp_leading_limit_of_strictAnti (fun n => 1 + point n) hx ha b hb 0
    (fun n hn => (Nat.not_lt_zero n hn).elim)
  simpa only [he, h0] using ht

end Secondgen.Admission
