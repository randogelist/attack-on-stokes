import Mathlib

/-! Explicit bounds for the four logarithms in the uniform odd zeta comparison.
The six-term truncation suffices even with Mathlib's geometric upper remainder.
-/

namespace UniformOddZeta

private theorem logSumSix (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  change (∑ i ∈ Finset.range (0 + 1 + 1 + 1 + 1 + 1 + 1), f i) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]

set_option maxHeartbeats 800000 in
theorem logTwentySeventhsLower :
    (10498 : ℝ) / 10000 < Real.log (20 / 7) := by
  have h := Real.sum_range_le_log_div (x := (13 : ℝ) / 27)
    (by norm_num) (by norm_num) 6
  rw [logSumSix] at h
  norm_num at h ⊢
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem logTwoUpper : Real.log 2 < 6932 / 10000 := by
  have h := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) 6
  rw [logSumSix] at h
  norm_num at h ⊢
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem logSeventeenSeventhsLower :
    (8873 : ℝ) / 10000 < Real.log (17 / 7) := by
  have h := Real.sum_range_le_log_div (x := (5 : ℝ) / 12)
    (by norm_num) (by norm_num) 6
  rw [logSumSix] at h
  norm_num at h ⊢
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem logSevenThirdsLower :
    (8472 : ℝ) / 10000 < Real.log (7 / 3) := by
  have h := Real.sum_range_le_log_div (x := (2 : ℝ) / 5)
    (by norm_num) (by norm_num) 6
  rw [logSumSix] at h
  norm_num at h ⊢
  linarith only [h]

theorem logBounds :
    (10498 : ℝ) / 10000 < Real.log (20 / 7) ∧
    Real.log 2 < 6932 / 10000 ∧
    (8873 : ℝ) / 10000 < Real.log (17 / 7) ∧
    (8472 : ℝ) / 10000 < Real.log (7 / 3) :=
  ⟨logTwentySeventhsLower, logTwoUpper, logSeventeenSeventhsLower, logSevenThirdsLower⟩

end UniformOddZeta
