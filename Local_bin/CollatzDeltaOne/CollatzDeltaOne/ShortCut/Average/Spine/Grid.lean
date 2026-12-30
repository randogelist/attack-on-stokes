import Mathlib

/-! The integer grid, its logarithmic growth and the unaltered two-term cost. -/
namespace CollatzDeltaOne.ShortCut.Average
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def firstRank : ℕ := 12 * 2^34

def grid : ℕ → ℕ
  | 0 => firstRank
  | j+1 => 101 * grid j / 100

def stopRank (j : ℕ) : ℕ := 805 * grid j / 1000

theorem grid_large (j : ℕ) : 100 ≤ grid j := by
  induction j with
  | zero => change 100 ≤ firstRank; unfold firstRank; norm_num
  | succ j ih => change 100 ≤ 101 * grid j / 100; omega

theorem grid_strict (j : ℕ) : grid j < grid (j+1) := by
  have hh := grid_large j
  change grid j < 101 * grid j / 100
  omega

theorem stop_before (j : ℕ) : stopRank j < grid j := by
  have hh := grid_large j
  unfold stopRank
  omega

def projectionCost (j : ℕ) : ℝ :=
  let x := Real.log (grid j : ℝ)
  let a := ((x-7/2)^2-100)/(147/10)
  9/2 * Real.sqrt 6020 * x * Real.exp (x/2-a) +
    36120 * Real.sqrt x * Real.exp (-(3/2)*x)

private theorem grid_start (j : ℕ) : firstRank ≤ grid j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (grid_strict j).le

/-- 2^451 ≤ (12 · 2^34)^12. This calculation never evaluates L. -/
theorem log_firstRank : (521:ℝ)/20 ≤ Real.log (firstRank : ℝ) := by
  have he : (2:ℝ)^19 ≤ (3:ℝ)^12 := by norm_num
  have hs := Real.log_le_log (by positivity : 0 < (2:ℝ)^19) he
  rw [Real.log_pow, Real.log_pow] at hs
  have hf : (firstRank:ℝ) = 3 * (2:ℝ)^36 := by unfold firstRank; norm_num
  rw [hf, Real.log_mul (by norm_num : (3:ℝ) ≠ 0)
    (by positivity : (2:ℝ)^36 ≠ 0), Real.log_pow]
  push_cast at hs ⊢
  linarith only [hs, Real.log_two_gt_d9]

/-- Account for the integer rounding in every step before taking logs. -/
theorem grid_growth (j : ℕ) : 100999 * grid j ≤ 100000 * grid (j+1) := by
  have h : 100000 ≤ grid j := (show 100000 ≤ firstRank by
    unfold firstRank
    norm_num).trans (grid_start j)
  change 100999 * grid j ≤ 100000 * (101 * grid j / 100)
  omega

private theorem log_step {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : 100999*r ≤ 100000*s) :
    Real.log r + 247/25000 ≤ Real.log s := by
  have hq : r/s ≤ 100000/100999 := by
    rw [div_le_div_iff₀ hs (by norm_num)]
    linarith only [h]
  have hl := Real.log_le_sub_one_of_pos (div_pos hr hs)
  rw [Real.log_div hr.ne' hs.ne'] at hl
  linarith only [hq, hl]

theorem grid_log (j : ℕ) :
    521/20 + (j:ℝ) * (247/25000) ≤ Real.log (grid j : ℝ) := by
  induction j with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, grid] using log_firstRank
  | succ j ih =>
    have hp (k : ℕ) : (0:ℝ) < grid k :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 100) (grid_large k))
    have hg : 100999 * (grid j : ℝ) ≤ 100000 * (grid (j+1) : ℝ) := by
      exact_mod_cast grid_growth j
    rw [Nat.cast_succ]
    linarith only [ih, log_step (hp j) (hp (j+1)) hg]

end
end CollatzDeltaOne.ShortCut.Average
