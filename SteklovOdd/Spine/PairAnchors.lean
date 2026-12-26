import Spine.TwoMode
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two explicit lower bounds for the reciprocal profile, obtained
with the first and third cosine at fractions 1/3 and 3/5. -/

namespace SteklovOdd

theorem pair_anchor_third :
    2 / 3 ≤ oddCosRecip (1 / 3) ∧
      1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip (1 / 3) := by
  have ht : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 5 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5 ^ 2 + 3 * 1 ^ 2)),
    pairMass, show 3 * (Real.pi * (1 / 3)) = Real.pi by ring, Real.sin_pi,
    show 2 * (Real.pi * (1 / 3)) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs : 173 / 100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  constructor
  · apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [h, hp, hs]
  · linarith only [h, hp, hs]

private theorem pair_sin_two_fifths : 95 / 100 ≤ Real.sin (2 * Real.pi / 5) := by
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hsq := pow_le_pow_left₀
    (show 0 ≤ Real.pi / 10 by linarith only [Real.pi_pos])
    (show Real.pi / 10 ≤ 315 / 1000 by linarith only [hp]) 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
  rw [show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring, Real.sin_pi_div_two_sub]
  linarith only [hsq, hc]

theorem pair_anchor_three_fifths :
    Real.pi * (3 / 5) + 1 ≤ Real.pi * oddCosRecip (3 / 5) ∧
      11 / 12 ≤ oddCosRecip (3 / 5) := by
  have ht : (3 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 10 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 10 ^ 2 + 3 * 1 ^ 2)),
    pairMass,
    show 2 * (Real.pi * (3 / 5)) = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi,
    show 3 * (Real.pi * (3 / 5)) = (Real.pi - Real.pi / 5) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_sub,
    show Real.pi * (3 / 5) = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub] at h
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs := Real.sin_le (x := Real.pi / 5) (by linarith only [Real.pi_pos])
  have hl : Real.pi * (3 / 5) + 1 ≤ Real.pi * oddCosRecip (3 / 5) := by
    linarith only [h, hp, hs, pair_sin_two_fifths]
  refine ⟨hl, ?_⟩
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [hl, hp]

end SteklovOdd
