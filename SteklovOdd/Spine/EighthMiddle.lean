import Spine.EighthSine
import Spine.FifthPair
import Spine.HeadTrace

/-! The three interior comparisons away from the first and last triples
on the eighths grid. Only the leftmost endpoint needs the trace bound. -/

namespace SteklovOdd

private theorem two_eighths_upper :
    oddCosRecip (2 / 8) * Real.pi ≤
      13 / 30 * Real.pi + 38 / 45 * Real.sin (Real.pi / 4) := by
  have ht : (2 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_head_trace ht) Real.pi_pos.le
  change oddCosRecip (2 / 8) * Real.pi ≤
    (1 / 5 + 4 / 5 * cosineFraction (2 / 8) + 2 / 15 * thirdFraction (2 / 8)) * Real.pi at h
  have hc := first_scaled (2 / 8)
  have hs := third_scaled (2 / 8)
  rw [show 3 * (Real.pi * (2 / 8)) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub] at hs
  rw [show Real.pi * (2 / 8) = Real.pi / 4 by ring] at hc
  linarith only [h, hc, hs]

private theorem four_eighths_upper :
    oddCosRecip (4 / 8) * Real.pi ≤ (2 * Real.pi + 2) / 3 := by
  have h := scaled_recip_upper (t := 4 / 8) ⟨by norm_num, by norm_num⟩
  rw [show Real.pi * (4 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
  linarith only [h]

private theorem sin_five_eighths :
    Real.sin (Real.pi * (5 / 8)) = Real.sin (3 * Real.pi / 8) := by
  rw [show Real.pi * (5 / 8) = Real.pi - 3 * Real.pi / 8 by ring, Real.sin_pi_sub]

theorem oddCosRecip_eighths_second_margin :
    oddCosRecip (2 / 8) + oddCosRecip (4 / 8) + 1 / 150 < 2 * oddCosRecip (3 / 8) := by
  have ht : (3 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 5 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5 ^ 2 + 3 * 1 ^ 2)),
    pairMass,
    show 2 * (Real.pi * (3 / 8)) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    show 3 * (Real.pi * (3 / 8)) = Real.pi / 8 + Real.pi by ring, Real.sin_add_pi,
    show Real.pi * (3 / 8) = 3 * Real.pi / 8 by ring] at h
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [h, hp, two_eighths_upper, four_eighths_upper,
    eighth_sines.1.2, eighth_sines.2.1.2, eighth_sines.2.2.1]

theorem oddCosRecip_eighths_third_margin :
    oddCosRecip (3 / 8) + oddCosRecip (5 / 8) + 1 / 320 < 2 * oddCosRecip (4 / 8) := by
  have hx := scaled_recip_upper (t := 3 / 8) ⟨by norm_num, by norm_num⟩
  have hz := scaled_recip_upper (t := 5 / 8) ⟨by norm_num, by norm_num⟩
  rw [show Real.pi * (3 / 8) = 3 * Real.pi / 8 by ring] at hx
  rw [sin_five_eighths] at hz
  have ht : (4 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 7 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 7 ^ 2 + 3 * 1 ^ 2)),
    pairMass, show 2 * (Real.pi * (4 / 8)) = Real.pi by ring, Real.sin_pi,
    show 3 * (Real.pi * (4 / 8)) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    show Real.pi * (4 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [hx, hz, h, hp, eighth_sines.2.2.2]

theorem oddCosRecip_eighths_fourth_margin :
    oddCosRecip (4 / 8) + oddCosRecip (6 / 8) + 1 / 200 < 2 * oddCosRecip (5 / 8) := by
  have hz := scaled_recip_upper (t := 6 / 8) ⟨by norm_num, by norm_num⟩
  rw [show Real.pi * (6 / 8) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub] at hz
  have ht : (5 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 13 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 13 ^ 2 + 3 * 1 ^ 2)),
    pairMass, sin_five_eighths,
    show 2 * (Real.pi * (5 / 8)) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    show 3 * (Real.pi * (5 / 8)) = (Real.pi - Real.pi / 8) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_sub] at h
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [four_eighths_upper, hz, h, hp,
    eighth_sines.1.2, eighth_sines.2.1.2, eighth_sines.2.2.1]

theorem oddCosRecip_eighths_second :
    oddCosRecip (2 / 8) + oddCosRecip (4 / 8) < 2 * oddCosRecip (3 / 8) := by
  linarith only [oddCosRecip_eighths_second_margin]

theorem oddCosRecip_eighths_third :
    oddCosRecip (3 / 8) + oddCosRecip (5 / 8) < 2 * oddCosRecip (4 / 8) := by
  linarith only [oddCosRecip_eighths_third_margin]

theorem oddCosRecip_eighths_fourth :
    oddCosRecip (4 / 8) + oddCosRecip (6 / 8) < 2 * oddCosRecip (5 / 8) := by
  linarith only [oddCosRecip_eighths_fourth_margin]

end SteklovOdd
