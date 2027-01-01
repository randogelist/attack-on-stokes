-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Stack

/-! The total incoming affine gain at a fixed odd count, with arbitrary starting parity. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

noncomputable def pulse (k y x t : ℕ) : ℝ :=
  if oddCount x t = k ∧ advance x t = y then gain x t else 0

theorem pulse_nn (k y x t : ℕ) : 0 ≤ pulse k y x t := by
  unfold pulse
  split
  · exact (gain_pos ..).le
  · exact le_rfl

private theorem extra_nn (k y x t : ℕ) : 0 ≤
    if y % 3 = 2 ∧ 0 < k then 3 / 2 * pulse (k - 1) (back y) x t else 0 := by
  split
  · exact mul_nonneg (by norm_num) (pulse_nn ..)
  · exact le_rfl

theorem pulse_step (k y x t : ℕ) :
    pulse k y x (t + 1) ≤ pulse k (2 * y) x t / 2 +
    (if y % 3 = 2 ∧ 0 < k then 3 / 2 * pulse (k - 1) (back y) x t else 0) := by
  by_cases he : oddCount x (t + 1) = k ∧ advance x (t + 1) = y
  · have ho : oddCount x t + advance x t % 2 = k := he.1
    have ht : tmap (advance x t) = y := by
      rw [Slide.add] at he
      exact he.2
    rw [pulse, ite_eq_left he, gain_add, show gain (advance x t) 1 =
        (3 : ℝ) ^ (advance x t % 2) / 2 by simp [gain, oddCount]]
    rcases Nat.mod_two_eq_zero_or_one (advance x t) with ev|od
    · have hw : advance x t = 2 * y := by unfold tmap at ht; split at ht <;> omega
      refine le_add_of_le_of_nonneg ?_ (extra_nn ..)
      rw [pulse, ite_eq_left (And.intro (by omega : oddCount x t = k) hw), ev, pow_zero]
      exact le_of_eq (by ring)
    · have hy := step_back (Nat.odd_iff.mpr od)
      rw [ht] at hy
      have hh : 0 < k := by omega
      refine le_add_of_nonneg_of_le (div_nonneg (pulse_nn ..) (by norm_num)) ?_
      rw [ite_eq_left ⟨hy.1, hh⟩, pulse,
        ite_eq_left (And.intro (by omega : oddCount x t = k - 1) hy.2.1.symm),
        od, pow_one, mul_comm]
  · rw [pulse, ite_eq_right he]
    exact add_nonneg (div_nonneg (pulse_nn ..) (by norm_num)) (extra_nn ..)

noncomputable def incoming (S : Finset ℕ) (D k y : ℕ) : ℝ :=
  ∑ t ∈ range D, ∑ x ∈ S, pulse k y x t

theorem incoming_step (S : Finset ℕ) (D k y : ℕ) :
    incoming S (D + 1) k y ≤ (if k = 0 then 1 else 0) +
      (incoming S D k (2 * y) / 2 +
      if y % 3 = 2 ∧ 0 < k then 3 / 2 * incoming S D (k - 1) (back y) else 0) := by
  unfold incoming
  rw [sum_range_succ', add_comm (∑ _t ∈ range D, _) (∑ x ∈ S, pulse k y x 0)]
  refine add_le_add ?_ ?_
  · by_cases h : k = 0
    · simp [pulse, oddCount, advance, gain, h]
      split <;> norm_num
    · simp [pulse, oddCount, advance, Ne.symm h, h]
  · refine (sum_le_sum (fun t _ => sum_le_sum (fun x _ => pulse_step k y x t))).trans_eq ?_
    by_cases h : y % 3 = 2 ∧ 0 < k
    · simp only [ite_eq_left h, sum_add_distrib, ← sum_div, ← mul_sum]
    · simp only [ite_eq_right h, add_zero, ← sum_div]

theorem incoming_bound (S : Finset ℕ) (D k y : ℕ) :
    incoming S D k y ≤ 2 * rho k y := by
  induction D generalizing k y with
  | zero =>
    rw [incoming, sum_range_zero]
    exact mul_nonneg (by norm_num) (rho_nn ..)
  | succ D ih =>
    refine (incoming_step S D k y).trans ?_
    cases k with
    | zero =>
      have h := ih 0 (2 * y)
      simp only [rho_zero, lt_self_iff_false, and_false, ite_false, ite_true] at h ⊢
      linarith only [h]
    | succ k =>
      have h1 := ih (k + 1) (2 * y)
      have h2 := ih k (back y)
      rw [rho_step k y]
      by_cases h : y % 3 = 2 <;> simp [h] <;> linarith only [h1, h2]

end CollatzLocal.Power
end
