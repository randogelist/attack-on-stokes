import Spine.FifthPair
import Spine.HeadTrace

/-! The two remaining interior triples on the sixths grid. A trace
bound on the first two modes is needed at the smallest fraction. -/

namespace SteklovOdd

open Set

private theorem scaled_sixth :
    oddCosRecip (1 / 6) * Real.pi ≤ (16 / 45) * Real.pi + 4 / 9 := by
  have ht : (1 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_head_trace ht) Real.pi_pos.le
  have hc : cosineFraction (1 / 6) * Real.pi = Real.pi / 6 + 1 / 2 := by
    rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne',
      show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    ring
  have hs : Real.sin (3 * (Real.pi * (1 / 6))) / (3 * Real.pi) * Real.pi = 1 / 3 := by
    rw [show 3 * (Real.pi * (1 / 6)) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      div_mul_eq_div_div, div_mul_cancel₀ _ Real.pi_pos.ne']
  linarith only [h, hc, hs]

private theorem scaled_half :
    oddCosRecip (1 / 2) * Real.pi ≤ (2 * Real.pi + 2) / 3 := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_sharper_bound ht) Real.pi_pos.le
  have hc : cosineFraction (1 / 2) * Real.pi = Real.pi / 2 + 1 := by
    rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne',
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  linarith only [h, hc]

theorem oddCosRecip_sixths_left_margin :
    oddCosRecip (1 / 6) + oddCosRecip (1 / 2) + 1 / 40 < 2 * oddCosRecip (1 / 3) := by
  have ht : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 5 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5 ^ 2 + 3 * 1 ^ 2)),
    pairMass, show 3 * (Real.pi * (1 / 3)) = Real.pi by ring, Real.sin_pi,
    show 2 * (Real.pi * (1 / 3)) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs : 173 / 100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [scaled_sixth, scaled_half, h, hp, hs]

theorem oddCosRecip_sixths_middle_margin :
    oddCosRecip (1 / 3) + oddCosRecip (2 / 3) + 1 / 80 < 2 * oddCosRecip (1 / 2) := by
  refine oddCosRecip_pair_margin ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs : Real.sqrt 3 ≤ 174 / 100 := by rw [Real.sqrt_le_iff]; norm_num
  have h₃ : Real.sin (3 * (Real.pi * (1 / 2))) = -1 := by
    rw [show 3 * (Real.pi * (1 / 2)) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [pairMass, h₃, show 2 * (Real.pi * (1 / 2)) = Real.pi by ring, Real.sin_pi,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  linarith only [hp, hs]

theorem oddCosRecip_sixths_left :
    oddCosRecip (1 / 6) + oddCosRecip (1 / 2) < 2 * oddCosRecip (1 / 3) := by
  linarith only [oddCosRecip_sixths_left_margin]

theorem oddCosRecip_sixths_middle :
    oddCosRecip (1 / 3) + oddCosRecip (2 / 3) < 2 * oddCosRecip (1 / 2) := by
  linarith only [oddCosRecip_sixths_middle_margin]

end SteklovOdd
