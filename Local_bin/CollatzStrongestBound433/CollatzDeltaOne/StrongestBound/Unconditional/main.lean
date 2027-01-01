import CollatzDeltaOne.StrongestBound.Unconditional.Transfer
import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Interval

/-!
The endpoint for all fixed progressions and the inclusive positive count.
The two original r5 floors remain in the statement.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (243322483044101087644460 : ℝ) / 10^14598 < δ ∧
      (1 : ℝ) / 2^48416 < δ :=
  of_interval interval_bound

theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) : 3 * (n+1) ≤ 2^38053 * count n :=
  (cutoffs_of_interval interval_bound n hn).1

theorem progression_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (2*n+1) ≤ 2 * (2^38053 * apCount 3 2 n) :=
  (cutoffs_of_interval interval_bound n hn).2

theorem positiveRoot {δ : ℝ} (hd : HasDensity δ) :
    δ^2 * (1 - δ) = 0 ↔ δ = 1 := by
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) (r7_floor interval_bound hd)
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hp.ne'), sub_eq_zero, eq_comm]

theorem monks :
    ∃ δ : ℝ, HasDensity δ ∧ (3 : ℝ) / 2^38053 ≤ δ ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto defect atTop (𝓝 (δ^2 * (1-δ))) ∧
      (Tendsto defect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hd, _, _, hl, _⟩ := main
  exact ⟨δ, hd, hl, monks_limit hd, defect_limit hd,
    zero_iff_one hd (lt_of_lt_of_le (by positivity) hl)⟩

#print axioms interval_bound
#print axioms all_cutoffs
#print axioms progression_cutoffs
#print axioms monks
#print axioms positiveRoot
#print axioms CollatzDeltaOne.StrongestBound.Unconditional.main

end CollatzDeltaOne.StrongestBound.Unconditional
