import Spine.HeadSquare
import Spine.SeventhSine

/-! A tight comparison for the first triple of the sevenths grid.
The middle trial has coefficients (31,8). -/

namespace SteklovOdd

open Set

private theorem first_seventh_scaled :
    oddCosRecip (1 / 7) * Real.pi ≤ Real.pi / 5 + 809 / 1000 := by
  obtain ⟨⟨_, hu⟩, ⟨_, hv⟩, ⟨_, hw⟩⟩ := seventh_sines
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  apply oddCosRecip_head_square (q := 32085 / 10000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  · rw [show 2 * (Real.pi * (1 / 7)) = 2 * Real.pi / 7 by ring,
      show Real.pi * (1 / 7) = Real.pi / 7 by ring]
    linarith only [hu, hv, hp]
  · rw [show 2 * (Real.pi * (1 / 7)) = 2 * Real.pi / 7 by ring,
      show 3 * (Real.pi * (1 / 7)) = 3 * Real.pi / 7 by ring,
      show Real.pi * (1 / 7) = Real.pi / 7 by ring]
    linarith only [hu, hv, hw, hp]

private theorem third_seventh_scaled :
    oddCosRecip (3 / 7) * Real.pi ≤ Real.pi / 5 + 194145 / 100000 := by
  obtain ⟨⟨_, hu⟩, ⟨hv, _⟩, ⟨_, hw⟩⟩ := seventh_sines
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  have he : Real.sin (2 * (Real.pi * (3 / 7))) = Real.sin (Real.pi / 7) := by
    rw [show 2 * (Real.pi * (3 / 7)) = Real.pi - Real.pi / 7 by ring, Real.sin_pi_sub]
  have he' : Real.sin (3 * (Real.pi * (3 / 7))) = -Real.sin (2 * Real.pi / 7) := by
    rw [show 3 * (Real.pi * (3 / 7)) = 2 * Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]
  apply oddCosRecip_head_square (q := 5652 / 1000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  · rw [he, show Real.pi * (3 / 7) = 3 * Real.pi / 7 by ring]
    linarith only [hu, hw, hp]
  · rw [he, he', show Real.pi * (3 / 7) = 3 * Real.pi / 7 by ring]
    linarith only [hu, hv, hw, hp]

theorem oddCosRecip_sevenths_left_margin :
    oddCosRecip (1 / 7) + oddCosRecip (3 / 7) + 1 / 20000 < 2 * oddCosRecip (2 / 7) := by
  obtain ⟨⟨hu, _⟩, ⟨hv, _⟩, ⟨hw, _⟩⟩ := seventh_sines
  have hp : 31415 / 10000 < Real.pi := (by norm_num : (31415 : ℝ) / 10000 = 3.1415).trans_lt
    Real.pi_gt_d4
  have ht : (2 / 7 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 31 8
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 31 ^ 2 + 3 * 8 ^ 2)),
    pairMass, show 3 * (Real.pi * (2 / 7)) = Real.pi - Real.pi / 7 by ring, Real.sin_pi_sub,
    show 2 * (Real.pi * (2 / 7)) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub,
    show Real.pi * (2 / 7) = 2 * Real.pi / 7 by ring] at h
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [first_seventh_scaled, third_seventh_scaled, h, hp, hu, hv, hw]

theorem oddCosRecip_sevenths_left :
    oddCosRecip (1 / 7) + oddCosRecip (3 / 7) < 2 * oddCosRecip (2 / 7) := by
  linarith only [oddCosRecip_sevenths_left_margin]

end SteklovOdd
