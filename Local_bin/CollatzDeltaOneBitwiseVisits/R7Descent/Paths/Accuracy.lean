-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Count
public import R7Descent.Base.ShiftCode

/-! Deterministic inequalities for the height and the count of odd steps. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

variable {x t i L : ℕ}

noncomputable def drop : ℝ := Real.log 2 - Real.log 3 / 2

theorem drop_range : 0.14 ≤ drop ∧ drop ≤ 0.15 := by
  unfold drop
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

theorem positive (hx : 0 < x) (t : ℕ) : 0 < advance x t := state_pos hx t

theorem height_band (hx : 0 < x) (t : ℕ) :
    Real.log x - t ≤ Real.log (advance x t) ∧ Real.log (advance x t) ≤ Real.log x + t := by
  have hy : 0 < advance x t := positive hx t
  have h1 := Real.log_le_log (show (0 : ℝ) < x by positivity)
    (show (x : ℝ) ≤ 2 ^ t * (advance x t : ℝ) by exact_mod_cast state_floor x t)
  have h2 := Real.log_le_log (show (0 : ℝ) < advance x t by positivity)
    (show (advance x t : ℝ) ≤ 2 ^ t * (x : ℝ) by exact_mod_cast state_growth x t)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1 h2
  have hl := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg t)
  constructor <;> linarith only [h1, h2, hl]

theorem height_eq (hx : 0 < x) (ht : 2 ^ t ≤ x) :
    let err := Real.log (advance x t) + drop * t - Real.log x
    let drift := ((oddCount x t : ℝ) - t / 2) * Real.log 3
    drift ≤ err ∧ err ≤ drift + 1 := by
  have hy : 0 < advance x t := positive hx t
  have lo : (3 : ℝ) ^ oddCount x t * x ≤ 2 ^ t * advance x t := by
    exact_mod_cast advance_lower x t
  have hi : (2 : ℝ) ^ t * advance x t ≤ 3 ^ oddCount x t * (2 * (x : ℝ)) := by
    exact_mod_cast (Nat.mul_le_mul_left (2 ^ t) (Nat.le_succ (advance x t))).trans
      ((advance_upper x t).trans (Nat.mul_le_mul_left _ (show x + 2 ^ t ≤ 2 * x by omega)))
  have h1 := Real.log_le_log (by positivity) lo
  have h2 := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h1 h2
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  dsimp only [drop]
  constructor <;> linarith only [h1, h2, Real.log_two_lt_d9]

def Accurate (x t : ℕ) (R : ℝ) : Prop :=
  |Real.log (advance x t) + drop * t - Real.log x| ≤ R ∧
  |2 * (oddCount x t : ℝ) - t| ≤ R

theorem Accurate.loosen {R S : ℝ} (h : Accurate x t R) (le : R ≤ S) :
    Accurate x t S := ⟨h.1.trans le, h.2.trans le⟩

theorem short_accuracy (hx : 0 < x) (t : ℕ) : Accurate x t (2 * (t : ℝ)) := by
  obtain ⟨a, b⟩ := height_band hx t
  have u := mul_le_mul_of_nonneg_right drop_range.2 (Nat.cast_nonneg t)
  have l := mul_le_mul_of_nonneg_right drop_range.1 (Nat.cast_nonneg t)
  have h : (oddCount x t : ℝ) ≤ t := by exact_mod_cast count_le x t
  constructor <;> rw [abs_le] <;> constructor <;> linarith only
    [a, b, u, l, h, Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) (oddCount x t)]

theorem Accurate.concat {R S : ℝ} (a : Accurate x i R) (b : Accurate (advance x i) t S) :
    Accurate x (i + t) (R + S) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold Accurate
  rw [Slide.add, joint, Nat.cast_add, Nat.cast_add]
  rw [abs_le] at a1 a2 b1 b2
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a1, a2, b1, b2]

end CollatzLocal.Power
end
