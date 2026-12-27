import EmporerAllDimensions.DimensionFractal.Spine.Geometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Logarithmic growth of ternary box counts

A factor of at most two in the count gives an explicit error bounded by
log(2) / (r log(3)) at every positive resolution. The optional recurrence
below supplies that comparison by an exact integer identity.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

open Filter
open scoped Topology

theorem box_formula (b : ℕ → ℕ) (h₀ : b 0 = 1)
    (hs : ∀ r : ℕ, b (r+1) + 1 = 5 * b r + 2 * 3^r) (r : ℕ) :
    4 * b r + 4 * 3^r = 7 * 5^r + 1 := by
  induction r with
  | zero => norm_num [h₀]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    have h := hs r
    omega

theorem box_bounds (b : ℕ → ℕ)
    (hf : ∀ r : ℕ, 4 * b r + 4 * 3^r = 7 * 5^r + 1) (r : ℕ) :
    5^r ≤ b r ∧ b r ≤ 2 * 5^r := by
  have hcmp : 4 * (3 : ℕ)^r ≤ 3 * 5^r + 1 := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ, pow_succ]
      have hp : 0 < (5 : ℕ)^r := pow_pos (by decide) _
      omega
  have hp : 0 < (5 : ℕ)^r := pow_pos (by decide) _
  have h := hf r
  omega

theorem box_log_bounds (r k : ℕ) (hr : 0 < r)
    (hk : 5^r ≤ k ∧ k ≤ 2 * 5^r) :
    Real.log 5 / Real.log 3 ≤ Real.log (k : ℝ) / Real.log ((3 : ℝ)^r) ∧
    Real.log (k : ℝ) / Real.log ((3 : ℝ)^r) ≤
      Real.log 5 / Real.log 3 + (Real.log 2 / Real.log 3) / (r : ℝ) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlo : (5 : ℝ)^r ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hhi : (k : ℝ) ≤ 2 * (5 : ℝ)^r := by exact_mod_cast hk.2
  have hp : 0 < (5 : ℝ)^r := pow_pos (by norm_num) _
  have hd : 0 < Real.log ((3 : ℝ)^r) := by
    rw [Real.log_pow]
    exact mul_pos hr' (Real.log_pos (by norm_num))
  have hbase : Real.log ((5 : ℝ)^r) / Real.log ((3 : ℝ)^r) =
      Real.log 5 / Real.log 3 := by
    rw [Real.log_pow, Real.log_pow, mul_div_mul_left _ _ hr'.ne']
  constructor
  · exact hbase.symm.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hp hlo) hd.le)
  · calc
      _ ≤ Real.log (2 * (5 : ℝ)^r) / Real.log ((3 : ℝ)^r) :=
        div_le_div_of_nonneg_right (Real.log_le_log (hp.trans_le hlo) hhi) hd.le
      _ = _ := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
          add_comm (Real.log 2), add_div, hbase, Real.log_pow, div_mul_eq_div_div_swap]

/-- Every sequence satisfying the two uniform box bounds has the same limit. -/
theorem box_limit (b : ℕ → ℕ) (hb : ∀ r : ℕ, 5^r ≤ b r ∧ b r ≤ 2 * 5^r) :
    Tendsto (fun r : ℕ => Real.log (b r : ℝ) / Real.log ((3 : ℝ)^r)) atTop
      (𝓝 (Real.log 5 / Real.log 3)) := by
  have hconst : Tendsto (fun _ : ℕ => Real.log 5 / Real.log 3) atTop
      (𝓝 (Real.log 5 / Real.log 3)) := tendsto_const_nhds
  have hu : Tendsto (fun r : ℕ =>
      Real.log 5 / Real.log 3 + (Real.log 2 / Real.log 3) / (r : ℝ)) atTop
      (𝓝 (Real.log 5 / Real.log 3)) := by
    simpa only [add_zero] using
      hconst.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 / Real.log 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst hu ?_ ?_
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun r hr => (box_log_bounds r (b r) hr (hb r)).1
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun r hr => (box_log_bounds r (b r) hr (hb r)).2

end EmporerAllDimensions.DimensionFractal
