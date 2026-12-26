import LihWang.Spine.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SimpRw

/-! Finite chord weights for a polynomial written in ascending powers. -/

namespace LihWang

noncomputable def w (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), t ^ i

theorem w_zero (t : ℝ) : w 0 t = 1 := by
  simp [w]

private theorem w_succ (j : ℕ) (t : ℝ) :
    w (j + 1) t = w j t + t ^ (j + 1) := by
  unfold w
  rw [Finset.sum_range_succ]

theorem w_one (t : ℝ) : w 1 t = 1 + t := by
  calc
    w 1 t = w 0 t + t ^ (1 : ℕ) := w_succ 0 t
    _ = 1 + t := by rw [w_zero, pow_one]

private theorem w_step (j : ℕ) (t : ℝ) :
    w (j + 1) t = 1 + t * w j t := by
  induction j with
  | zero => simp [w_zero, w_one]
  | succ j ih =>
    conv_lhs => rw [w_succ, ih]
    rw [w_succ, pow_succ t (j + 1)]
    ring

theorem monomialGap (j : ℕ) (t : ℝ) :
    t - t ^ (j + 2) = t * (1 - t) * w j t := by
  induction j with
  | zero => rw [w_zero]; ring
  | succ j ih =>
    rw [w_succ, mul_add, ← ih]
    ring

theorem w_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w j t := by
  induction j with
  | zero => rw [w_zero]; exact zero_le_one
  | succ j ih =>
    rw [w_step]
    exact add_nonneg zero_le_one (mul_nonneg ht ih)

theorem w_linear (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    w j t ≤ (j : ℝ) + 1 := by
  induction j with
  | zero => simp [w_zero]
  | succ j ih =>
    rw [w_step, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right ht' (w_nonneg j ht)]

theorem w_half (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    w j t ≤ 2 := by
  induction j with
  | zero => rw [w_zero]; norm_num
  | succ j ih =>
    rw [w_step]
    linarith [mul_le_mul ht' ih (w_nonneg j ht) (by norm_num : (0 : ℝ) ≤ 1/2)]

private theorem split_first_three (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n+4), f k) =
      f 0 + f 1 + f 2 + ∑ j ∈ Finset.range (n+1), f (j+3) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  ring

/-- The degree-zero and degree-one terms vanish from the chord difference. -/
theorem polyGap (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (1-t) * (∑ k ∈ Finset.range (n+4), a k * (0 : ℝ)^k) +
      t * (∑ k ∈ Finset.range (n+4), a k * (1 : ℝ)^k) -
      (∑ k ∈ Finset.range (n+4), a k * t^k) =
      t * (1-t) * (a 2 + ∑ j ∈ Finset.range (n+1), w (j+1) t * a (j+3)) := by
  let F : ℕ → ℝ := fun k =>
    (1-t) * (a k * (0 : ℝ)^k) + t * (a k * (1 : ℝ)^k) - a k * t^k
  have h0 : F 0 = 0 := by simp [F] <;> ring
  have h1 : F 1 = 0 := by simp [F] <;> ring
  have h2 : F 2 = t * (1-t) * a 2 := by norm_num [F] <;> ring
  have h (j : ℕ) : F (j+3) = t * (1-t) * (w (j+1) t * a (j+3)) := by
    calc
      F (j+3) = (t - t^((j+1)+2)) * a (j+3) := by
        dsimp [F]
        rw [zero_pow (show j+3 ≠ 0 from Nat.succ_ne_zero (j+2)), one_pow]
        ring
      _ = _ := by rw [monomialGap]; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  change (∑ k ∈ Finset.range (n+4), F k) = _
  rw [split_first_three, h0, h1, h2]
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

end LihWang
