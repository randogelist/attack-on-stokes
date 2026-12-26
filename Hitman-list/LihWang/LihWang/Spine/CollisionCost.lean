import LihWang.Spine.Bounds

/-! The scalar cost of eliminating labels occurring exactly once.
A singleton can merge with any other singleton or with a repeated label.
The comparison with the derangement recurrence uses an extra repeated
label and a two-step induction. -/

namespace LihWang

/-- Here s counts singletons and b counts labels already repeated.
A merge of two singletons creates one more repeated label. -/
noncomputable def cost (z : ℝ) : ℕ → ℕ → ℝ
  | 0, b => z ^ b
  | 1, b => (b : ℝ) * z ^ b
  | s + 2, b => ((s + 1 : ℕ) : ℝ) * cost z s (b + 1) +
      (b : ℝ) * cost z (s + 1) b

theorem cost_add_two (z : ℝ) (s b : ℕ) :
    cost z (s + 2) b =
      ((s + 1 : ℕ) : ℝ) * cost z s (b + 1) + (b : ℝ) * cost z (s + 1) b := by
  rw [cost]

/-- At s = 0 the first summand has coefficient zero. -/
theorem cost_succ (z : ℝ) (s b : ℕ) :
    cost z (s + 1) b =
      (s : ℝ) * cost z (s - 1) (b + 1) + (b : ℝ) * cost z s b := by
  cases s with
  | zero => simp [cost]
  | succ i => exact cost_add_two z i b

theorem cost_nonneg {z : ℝ} (hz : 1 ≤ z) (s b : ℕ) : 0 ≤ cost z s b := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  induction s using Nat.twoStepInduction generalizing b
  · rw [cost]
    exact pow_nonneg hz0 _
  · rw [cost]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)
  · rename_i s ih₀ ih₁
    rw [cost_add_two]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih₀ (b + 1)))
      (mul_nonneg (Nat.cast_nonneg _) (ih₁ b))

/-- Slack in the cost estimate for adjoining one more repeated label. -/
private noncomputable def costSlack (z : ℝ) (s b : ℕ) : ℝ :=
  z * cost z s b + (s : ℝ) * cost z (s - 1) (b + 1) - cost z s (b + 1)

private theorem costSlack_step (z : ℝ) (s b : ℕ) :
    costSlack z (s + 2) b =
      ((s + 1 : ℕ) : ℝ) * costSlack z s (b + 1) +
      (b : ℝ) * costSlack z (s + 1) b +
      ((s + 1 : ℕ) : ℝ) * cost z s (b + 1) := by
  unfold costSlack
  rw [show s + 2 - 1 = s + 1 by omega, show s + 1 - 1 = s by omega,
      cost_add_two z s b, cost_add_two z s (b + 1), cost_succ z s (b + 1)]
  push_cast
  ring

private theorem costSlack_nonneg {z : ℝ} (hz : 1 ≤ z) (s b : ℕ) :
    0 ≤ costSlack z s b := by
  induction s using Nat.twoStepInduction generalizing b
  · have h : costSlack z 0 b = 0 := by
      simp [costSlack, cost, pow_succ] <;> ring
    exact h.ge
  · have h : costSlack z 1 b = 0 := by
      simp [costSlack, cost, pow_succ] <;> ring
    exact h.ge
  · rename_i s ih₀ ih₁
    rw [costSlack_step]
    exact add_nonneg
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih₀ (b + 1)))
        (mul_nonneg (Nat.cast_nonneg _) (ih₁ b)))
      (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg hz s (b + 1)))

theorem cost_extra_box {z : ℝ} (hz : 1 ≤ z) (s b : ℕ) :
    cost z s (b + 1) ≤
      z * cost z s b + (s : ℝ) * cost z (s - 1) (b + 1) := by
  exact sub_nonneg.mp (costSlack_nonneg hz s b)

/-- With no initially repeated labels the cost is bounded by the
derangement cycle weight, including degrees zero and one. -/
theorem cost_le_weight {z : ℝ} (hz : 1 ≤ z) (k : ℕ) :
    cost z k 0 ≤ derangementWeight z k := by
  induction k using Nat.twoStepInduction
  · simp [cost, derangementWeight]
  · simp [cost, derangementWeight]
  · rename_i k ih₀ ih₁
    have hz0 : 0 ≤ z := zero_le_one.trans hz
    have hzero : cost z (k + 1) 0 = (k : ℝ) * cost z (k - 1) 1 := by
      simpa only [Nat.cast_zero, zero_mul, add_zero] using cost_succ z k 0
    have hbox : cost z k 1 ≤ derangementWeight z (k + 1) +
        z * derangementWeight z k := by
      calc
        cost z k 1 ≤ z * cost z k 0 + (k : ℝ) * cost z (k - 1) 1 :=
          cost_extra_box hz k 0
        _ = cost z (k + 1) 0 + z * cost z k 0 := by rw [← hzero, add_comm]
        _ ≤ _ := add_le_add ih₁ (mul_le_mul_of_nonneg_left ih₀ hz0)
    rw [cost_add_two, Nat.cast_zero, zero_mul, add_zero, derangementWeight]
    exact mul_le_mul_of_nonneg_left hbox (Nat.cast_nonneg _)

end LihWang
