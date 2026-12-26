import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At threshold one half the two signed excesses factor through cos(2x).
Reflection across π/4 exchanges the two signs of this factor. -/

namespace SteklovOdd

noncomputable def pairMiddleValue (b x : ℝ) : ℝ :=
  max ((Real.cos x + b * Real.cos (2 * x)) ^ 2 - 1 / 2) 0 +
    max ((Real.cos x - b * Real.cos (2 * x)) ^ 2 - 1 / 2) 0

private theorem pair_max_add_le {p q A : ℝ} (hz : 0 ≤ A) (hp : p ≤ A)
    (hq : q ≤ A) (hs : p + q ≤ A) : max p 0 + max q 0 ≤ A := by
  rcases le_total p 0 with h | h
  · rw [max_eq_right h, zero_add]
    exact max_le hq hz
  rw [max_eq_left h]
  rcases le_total q 0 with h' | h'
  · rw [max_eq_right h', add_zero]
    exact hp
  rw [max_eq_left h']
  exact hs

private theorem pair_middle_factors (b y r : ℝ) (he : r = 2 * y ^ 2 - 1) :
    (y + b * r) ^ 2 - 1 / 2 + b ^ 2 * r = r * (1 + 2 * b * y) ^ 2 / 2 ∧
    (y - b * r) ^ 2 - 1 / 2 + b ^ 2 * r = r * (1 - 2 * b * y) ^ 2 / 2 ∧
    ((y + b * r) ^ 2 - 1 / 2) + ((y - b * r) ^ 2 - 1 / 2) =
      r + 2 * b ^ 2 * r ^ 2 := by
  rw [he]
  constructor
  · ring
  constructor <;> ring

private theorem pair_middle_positive (b y r : ℝ) (he : r = 2 * y ^ 2 - 1) (hr : 0 ≤ r) :
    max ((y + b * r) ^ 2 - 1 / 2) 0 + max ((y - b * r) ^ 2 - 1 / 2) 0 ≤
      r + b ^ 2 * r + 2 * b ^ 2 * r ^ 2 := by
  obtain ⟨hp, hm, hs⟩ := pair_middle_factors b y r he
  have hl := mul_nonneg (sq_nonneg b) hr
  have hq := mul_nonneg (sq_nonneg b) (sq_nonneg r)
  have h₁ := mul_nonneg hr (sq_nonneg (1 + 2 * b * y))
  have h₂ := mul_nonneg hr (sq_nonneg (1 - 2 * b * y))
  apply pair_max_add_le
  · linarith only [hr, hl, hq]
  · linarith only [hm, hs, h₂]
  · linarith only [hp, hs, h₁]
  · linarith only [hl, hs]

private theorem pair_middle_negative (b y r : ℝ) (he : r = 2 * y ^ 2 - 1)
    (hr : r ≤ 0) (hl : -1 ≤ r) :
    max ((y + b * r) ^ 2 - 1 / 2) 0 + max ((y - b * r) ^ 2 - 1 / 2) 0 ≤
      -(b ^ 2) * r + b ^ 2 * r ^ 2 := by
  obtain ⟨hp, hm, hs⟩ := pair_middle_factors b y r he
  have hb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hr
  have hq := mul_nonneg (sq_nonneg b) (sq_nonneg r)
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg (1 + 2 * b * y))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg (1 - 2 * b * y))
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b)
    (mul_nonpos_of_nonpos_of_nonneg hr (show 0 ≤ 1 + r by linarith only [hl]))
  apply pair_max_add_le
  · linarith only [hb, hq]
  · linarith only [hp, h₁, hq]
  · linarith only [hm, h₂, hq]
  · linarith only [hs, hr, h₃]

theorem pair_middle_point (b x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    pairMiddleValue b x + pairMiddleValue b (Real.pi / 2 - x) ≤
      (1 + 2 * b ^ 2) * Real.cos (2 * x) + 3 * b ^ 2 * Real.cos (2 * x) ^ 2 := by
  have hr : 0 ≤ Real.cos (2 * x) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hx.1, Real.pi_pos], by linarith only [hx.2]⟩
  have ha := pair_middle_positive b (Real.cos x) (Real.cos (2 * x)) (Real.cos_two_mul x) hr
  have he : Real.cos (2 * (Real.pi / 2 - x)) = -Real.cos (2 * x) := by
    rw [show 2 * (Real.pi / 2 - x) = Real.pi - 2 * x by ring, Real.cos_pi_sub]
  have hb := pair_middle_negative b (Real.cos (Real.pi / 2 - x))
    (Real.cos (2 * (Real.pi / 2 - x))) (Real.cos_two_mul _)
    (by rw [he]; exact neg_nonpos.mpr hr) (Real.neg_one_le_cos _)
  unfold pairMiddleValue
  refine (add_le_add ha hb).trans_eq ?_
  rw [he]
  ring

end SteklovOdd
