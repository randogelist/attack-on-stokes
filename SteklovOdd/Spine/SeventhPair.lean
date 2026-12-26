import Spine.SeventhSine
import Spine.FifthPair

/-! Strict midpoint tests for the two central triples on the sevenths grid.
The middle trial changes from (5, 1) to (9, 1) as the midpoint moves right. -/

namespace SteklovOdd

private theorem sin_four_sevenths :
    Real.sin (Real.pi * (4 / 7)) = Real.sin (3 * Real.pi / 7) := by
  rw [show Real.pi * (4 / 7) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub]

theorem oddCosRecip_sevenths_second_margin :
    oddCosRecip (2 / 7) + oddCosRecip (4 / 7) + 1 / 400 < 2 * oddCosRecip (3 / 7) := by
  refine oddCosRecip_pair_margin ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  rw [pairMass, sin_four_sevenths,
    show 2 * (Real.pi * (3 / 7)) = Real.pi - Real.pi / 7 by ring, Real.sin_pi_sub,
    show 3 * (Real.pi * (3 / 7)) = 2 * Real.pi / 7 + Real.pi by ring, Real.sin_add_pi,
    show Real.pi * (2 / 7) = 2 * Real.pi / 7 by ring,
    show Real.pi * (3 / 7) = 3 * Real.pi / 7 by ring]
  linarith only [hp, seventh_sines.1.1, seventh_sines.2.1.2, seventh_sines.2.2.1]

theorem oddCosRecip_sevenths_third_margin :
    oddCosRecip (3 / 7) + oddCosRecip (5 / 7) + 1 / 80 < 2 * oddCosRecip (4 / 7) := by
  have hx := scaled_recip_upper (t := 3 / 7) ⟨by norm_num, by norm_num⟩
  have hz := scaled_recip_upper (t := 5 / 7) ⟨by norm_num, by norm_num⟩
  have hy : (4 / 7 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower hy 9 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 9 ^ 2 + 3 * 1 ^ 2)),
    pairMass, sin_four_sevenths,
    show 2 * (Real.pi * (4 / 7)) = Real.pi / 7 + Real.pi by ring, Real.sin_add_pi,
    show 3 * (Real.pi * (4 / 7)) = (Real.pi - 2 * Real.pi / 7) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_sub] at h
  rw [show Real.pi * (3 / 7) = 3 * Real.pi / 7 by ring] at hx
  rw [show Real.pi * (5 / 7) = Real.pi - 2 * Real.pi / 7 by ring, Real.sin_pi_sub] at hz
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [hx, hz, h, hp, seventh_sines.1.2, seventh_sines.2.1.2, seventh_sines.2.2.1]

theorem oddCosRecip_sevenths_second :
    oddCosRecip (2 / 7) + oddCosRecip (4 / 7) < 2 * oddCosRecip (3 / 7) := by
  linarith only [oddCosRecip_sevenths_second_margin]

theorem oddCosRecip_sevenths_third :
    oddCosRecip (3 / 7) + oddCosRecip (5 / 7) < 2 * oddCosRecip (4 / 7) := by
  linarith only [oddCosRecip_sevenths_third_margin]

end SteklovOdd
