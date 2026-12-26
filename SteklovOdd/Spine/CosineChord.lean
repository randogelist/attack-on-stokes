import Spine.CosineFraction
import Mathlib.Analysis.Real.Pi.Bounds

/-! A strict midpoint margin for the first cosine on separated pairs.
Jordan's inequality controls the loss as the midpoint approaches one. -/

namespace SteklovOdd

private theorem cosine_chord_factor {d : ℝ} (hd : 1 / 4 ≤ d) (hu : d ≤ 1) :
    Real.pi < 2 * (3 - 2 * Real.cos (Real.pi * d)) := by
  have hl : Real.pi / 4 ≤ Real.pi * d := by
    rw [show Real.pi / 4 = Real.pi * (1 / 4) by ring]
    exact mul_le_mul_of_nonneg_left hd Real.pi_pos.le
  have hr : Real.pi * d ≤ Real.pi := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ 4 by norm_num)) hr hl
  rw [Real.cos_pi_div_four] at hc
  have hs : Real.sqrt 2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  linarith only [hp, hs, hc]

private theorem sine_chord_lower {m : ℝ} (hm : 1 / 2 ≤ m) (hu : m ≤ 1) :
    2 * (1 - m) ≤ Real.sin (Real.pi * m) := by
  have h := Real.le_sin_mul (x := 2 * (1 - m)) (by linarith only [hu]) (by linarith only [hm])
  rw [show Real.pi / 2 * (2 * (1 - m)) = Real.pi - Real.pi * m by ring, Real.sin_pi_sub] at h
  exact h

theorem cosine_chord_gap {x z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hs : 1 ≤ x + z) (hd : 1 / 2 ≤ z - x) :
    (1 + 2 * cosineFraction x) / 3 + (1 + 2 * cosineFraction z) / 3 <
      2 * cosineFraction ((x + z) / 2) := by
  let m := (x + z) / 2
  let d := (z - x) / 2
  have hm : 1 / 2 ≤ m := by unfold m; linarith only [hs]
  have hu : m < 1 := by unfold m; linarith only [hx.2, hz.2]
  have hf := cosine_chord_factor (d := d) (by unfold d; linarith only [hd])
    (by unfold d; linarith only [hx.1, hz.2])
  have hg : Real.pi * (1 - m) <
      (3 - 2 * Real.cos (Real.pi * d)) * Real.sin (Real.pi * m) := by
    calc
      _ < 2 * (3 - 2 * Real.cos (Real.pi * d)) * (1 - m) :=
        mul_lt_mul_of_pos_right hf (sub_pos.mpr hu)
      _ = (3 - 2 * Real.cos (Real.pi * d)) * (2 * (1 - m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sine_chord_lower hm hu.le)
        (by linarith only [hf, Real.pi_pos])
  have hsum : Real.sin (Real.pi * x) + Real.sin (Real.pi * z) =
      2 * Real.sin (Real.pi * m) * Real.cos (Real.pi * d) := by
    have he₁ : Real.pi * x = Real.pi * m - Real.pi * d := by unfold m d; ring
    have he₂ : Real.pi * z = Real.pi * m + Real.pi * d := by unfold m d; ring
    rw [he₁, he₂, Real.sin_sub, Real.sin_add]
    ring
  have he : (1 - m) * Real.pi + (Real.sin (Real.pi * x) + Real.sin (Real.pi * z)) <
      3 * Real.sin (Real.pi * m) := by
    linarith only [hg, hsum]
  have hdiv := (div_lt_div_iff_of_pos_right Real.pi_pos).mpr he
  rw [add_div, add_div (Real.sin (Real.pi * x)) (Real.sin (Real.pi * z)),
    mul_div_cancel_right₀ _ Real.pi_pos.ne', mul_div_assoc (3 : ℝ)] at hdiv
  unfold m at hdiv
  unfold cosineFraction
  linarith only [hdiv]

end SteklovOdd
