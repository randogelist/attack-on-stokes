import CollatzDeltaOne.AveragedPrefixes.Spine.Definitions

/-! A rational comparison for the logarithmic gain of one doubling. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem clock_pos : 0 < clock :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem clock_gain_lower : (7.22 : ℝ) < clock * Real.log 2 := by
  have hp : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hn : (4 : ℕ)^361 < 2^150 * 3^361 := by decide +kernel
  have hi : ((4 : ℝ)/3)^361 < 2^150 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hn
  have hl := Real.log_lt_log (by positivity) hi
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  unfold clock
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
  linarith only [hl]

theorem clock_top : Filter.Tendsto (fun n : ℕ => clock * Real.log (n : ℝ))
    Filter.atTop Filter.atTop := by
  have hl := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ))
      Filter.atTop Filter.atTop)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (b / clock))] with n hn
  exact (div_le_iff₀' clock_pos).mp hn

end CollatzDeltaOne.AveragedPrefixes
