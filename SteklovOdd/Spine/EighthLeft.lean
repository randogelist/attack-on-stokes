import Spine.EighthSine
import Spine.HeadTrace
import Spine.ThreeMode

/-! The first triple on the eighths grid. At the middle fraction
the fifth harmonic improves the lower bound. -/

namespace SteklovOdd

private theorem traced_upper {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip t * Real.pi ≤ Real.pi / 5 +
      4 / 5 * (Real.pi * t + Real.sin (Real.pi * t)) +
      2 / 15 * (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3) := by
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_head_trace ht) Real.pi_pos.le
  change oddCosRecip t * Real.pi ≤
    (1 / 5 + 4 / 5 * cosineFraction t + 2 / 15 * thirdFraction t) * Real.pi at h
  linarith only [h, first_scaled t, third_scaled t]

theorem oddCosRecip_eighths_left_margin :
    oddCosRecip (1 / 8) + oddCosRecip (3 / 8) + 1 / 400 < 2 * oddCosRecip (2 / 8) := by
  have hx := traced_upper (t := 1 / 8) ⟨by norm_num, by norm_num⟩
  have hz := traced_upper (t := 3 / 8) ⟨by norm_num, by norm_num⟩
  rw [show 3 * (Real.pi * (1 / 8)) = 3 * Real.pi / 8 by ring,
    show Real.pi * (1 / 8) = Real.pi / 8 by ring] at hx
  rw [show 3 * (Real.pi * (3 / 8)) = Real.pi / 8 + Real.pi by ring, Real.sin_add_pi,
    show Real.pi * (3 / 8) = 3 * Real.pi / 8 by ring] at hz
  have ht : (2 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := threeMode_lower ht 29 8 3
  rw [div_le_iff₀ (mul_pos Real.pi_pos
      (by norm_num : (0 : ℝ) < 29 ^ 2 + 3 * 8 ^ 2 + 5 * 3 ^ 2)),
    tripleMass, pairMass, show 5 * (Real.pi * (2 / 8)) = Real.pi / 4 + Real.pi by ring,
    Real.sin_add_pi, show 4 * (Real.pi * (2 / 8)) = Real.pi by ring, Real.sin_pi,
    show 3 * (Real.pi * (2 / 8)) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    show 2 * (Real.pi * (2 / 8)) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (2 / 8) = Real.pi / 4 by ring] at h
  have hp : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [hx, hz, h, hp, eighth_sines.1.2, eighth_sines.2.1.1, eighth_sines.2.2.2]

theorem oddCosRecip_eighths_left :
    oddCosRecip (1 / 8) + oddCosRecip (3 / 8) < 2 * oddCosRecip (2 / 8) := by
  linarith only [oddCosRecip_eighths_left_margin]

end SteklovOdd
