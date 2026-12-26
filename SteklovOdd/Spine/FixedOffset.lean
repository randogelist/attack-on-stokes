import Spine.CubicLimit
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! At a fixed number of mesh steps from the right endpoint, the cubic
deficit determines the leading term of the midpoint gap. -/

namespace SteklovOdd

open Filter
open scoped Topology

theorem scaled_deficit_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (1 - oddCosRecip (1 - a / n)))
      atTop (𝓝 (Real.pi ^ 2 / 6 * a ^ 3)) := by
  have hc : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hd : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
    hc.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 - a / n) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [sub_zero] using h₁.sub hd
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact sub_lt_self _ (div_pos ha (Nat.cast_pos.mpr hn))
  have h : Tendsto (fun n : ℕ =>
      (1 - oddCosRecip (1 - a / n)) / (1 - (1 - a / n)) ^ 3 * a ^ 3)
      atTop (𝓝 (Real.pi ^ 2 / 6 * a ^ 3)) :=
    (oddCosRecip_cubic_limit.comp ht).mul tendsto_const_nhds
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (1 - oddCosRecip (1 - a / n)) / (1 - (1 - a / n)) ^ 3 * a ^ 3 =
    (n : ℝ) ^ 3 * (1 - oddCosRecip (1 - a / n))
  rw [sub_sub_cancel, div_pow, div_div_eq_mul_div, div_mul_cancel₀ _ (pow_pos ha 3).ne',
    mul_comm]

theorem fixed_gap_limit {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      (2 * oddCosRecip (1 - a / n) - oddCosRecip (1 - (a + 1) / n) -
        oddCosRecip (1 - (a - 1) / n))) atTop (𝓝 (Real.pi ^ 2 * a)) := by
  have h₀ := zero_lt_one.trans ha
  have hl := scaled_deficit_limit (add_pos h₀ zero_lt_one)
  have hm := scaled_deficit_limit h₀
  have hr := scaled_deficit_limit (sub_pos.mpr ha)
  have h := (hl.add hr).sub (hm.add hm)
  rw [show Real.pi ^ 2 / 6 * (a + 1) ^ 3 + Real.pi ^ 2 / 6 * (a - 1) ^ 3 -
      (Real.pi ^ 2 / 6 * a ^ 3 + Real.pi ^ 2 / 6 * a ^ 3) = Real.pi ^ 2 * a by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  ring

/-- The threshold may depend on the fixed offset from the right endpoint. -/
theorem eventually_fixed_midpoint {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop,
      oddCosRecip (1 - (a + 1) / n) + oddCosRecip (1 - (a - 1) / n) <
        2 * oddCosRecip (1 - a / n) := by
  have hp := mul_pos (pow_pos Real.pi_pos 2) (zero_lt_one.trans ha)
  filter_upwards [(tendsto_order.mp (fixed_gap_limit ha)).1 0 hp] with n hn
  have h := pos_of_mul_pos_right hn (pow_nonneg (Nat.cast_nonneg n) 3)
  linarith only [h]

end SteklovOdd
