import Spine.TwoMode
import Spine.SharpProfile
import Spine.FifthSine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A two-frequency midpoint test. The trial 5 cos θ + cos 3θ
gives a strict margin at the remaining triple of the fifths grid. -/

namespace SteklovOdd

open Set

private theorem scaled_recip_upper {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    oddCosRecip t * Real.pi ≤
      (Real.pi + 2 * (Real.pi * t + Real.sin (Real.pi * t))) / 3 := by
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_sharper_bound ht) Real.pi_pos.le
  have he : cosineFraction t * Real.pi = Real.pi * t + Real.sin (Real.pi * t) := by
    rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm t]
  linarith only [h, he]

/-- A strict margin follows from a single trial in the middle and two
explicit upper estimates at the exterior fractions. -/
theorem oddCosRecip_pair_margin {x y z ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : (Real.pi + 2 * (Real.pi * x + Real.sin (Real.pi * x))) / 3 +
      (Real.pi + 2 * (Real.pi * z + Real.sin (Real.pi * z))) / 3 + ε * Real.pi <
        pairMass y 5 1 / 14) :
    oddCosRecip x + oddCosRecip z + ε < 2 * oddCosRecip y := by
  have hmid := twoMode_lower hy 5 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5 ^ 2 + 3 * 1 ^ 2))] at hmid
  apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
  linarith only [scaled_recip_upper hx, scaled_recip_upper hz, hmid, h]

theorem oddCosRecip_fifths_margin :
    oddCosRecip (1 / 5) + oddCosRecip (3 / 5) + 11 / 420 < 2 * oddCosRecip (2 / 5) := by
  refine oddCosRecip_pair_margin ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  have h₁ := Real.sin_le (x := Real.pi / 5) (by linarith only [Real.pi_pos])
  have h₃ : Real.sin (Real.pi * (3 / 5)) = Real.sin (2 * Real.pi / 5) := by
    rw [show Real.pi * (3 / 5) = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have h₄ : Real.sin (2 * (Real.pi * (2 / 5))) = Real.sin (Real.pi / 5) := by
    rw [show 2 * (Real.pi * (2 / 5)) = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have h₆ : Real.sin (3 * (Real.pi * (2 / 5))) = -Real.sin (Real.pi / 5) := by
    rw [show 3 * (Real.pi * (2 / 5)) = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi]
  rw [pairMass, h₃, h₄, h₆, show Real.pi * (1 / 5) = Real.pi / 5 by ring,
    show Real.pi * (2 / 5) = 2 * Real.pi / 5 by ring]
  linarith only [h₁, fifth_sine_gap]

theorem oddCosRecip_fifths :
    oddCosRecip (1 / 5) + oddCosRecip (3 / 5) < 2 * oddCosRecip (2 / 5) := by
  linarith only [oddCosRecip_fifths_margin]

end SteklovOdd
