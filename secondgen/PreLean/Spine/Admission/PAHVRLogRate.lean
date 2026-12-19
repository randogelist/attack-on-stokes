import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A positive limit after geometric rescaling determines the logarithmic growth rate. -/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem log_rate_of_scaled_limit {u : ℕ → ℝ} {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (h : Tendsto (fun r : ℕ => u r / a ^ r) atTop (𝓝 c)) :
    Tendsto (fun r : ℕ => Real.log (1 + u r) / (r : ℝ)) atTop (𝓝 (Real.log a)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hinv : Tendsto (fun r : ℕ => 1 / a ^ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  have hs : Tendsto (fun r : ℕ => (1 + u r) / a ^ r) atTop (𝓝 c) := by
    simpa only [add_div, zero_add] using hinv.add h
  have he : Tendsto (fun r : ℕ => Real.log ((1 + u r) / a ^ r) / (r : ℝ))
      atTop (𝓝 0) :=
    (hs.log hc.ne').div_atTop tendsto_natCast_atTop_atTop
  have ht := he.add_const (Real.log a)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually (lt_mem_nhds hc), eventually_gt_atTop (0 : ℕ)] with r hpos hr
  change 0 < (1 + u r) / a ^ r at hpos
  have hnum : 1 + u r ≠ 0 := fun hz => hpos.ne' (by rw [hz, zero_div])
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [Real.log_div hnum (pow_ne_zero _ ha0.ne'), Real.log_pow, sub_div,
    mul_div_cancel_left₀ _ hr0, sub_add_cancel]

end Secondgen.Admission
