import Spine.SineCubic
import Spine.EndpointChord
import Mathlib.Analysis.Real.Pi.Bounds

/-! Cubic estimates for the three angles r, 3r/4 and r/2
of the penultimate adjacent triple. -/

namespace SteklovOdd

theorem penultimate_angle_le {x : ℝ} (hu : 7 / 9 ≤ x) :
    Real.pi * (1 - x) ≤ 7 / 10 := by
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have h := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  rw [mul_sub, mul_one]
  linarith only [h, hp]

theorem deficit_le_small {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hu : 7 / 9 ≤ x) :
    1 - cosineFraction x ≤ 1 / 50 := by
  have hr := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2.le)
  have hc : (Real.pi * (1 - x)) ^ 3 ≤ 343 / 1000 :=
    (pow_le_pow_left₀ hr (penultimate_angle_le hu) 3).trans_eq (by norm_num)
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [cosine_deficit_eq]
  linarith only [(sine_defect_cubic hr).2, hc, Real.pi_gt_three]

private theorem small_sine_deficit_lower {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 7 / 10) :
    (39 / 40) * (r ^ 3 / 6) ≤ r - Real.sin r := by
  have hs : r ^ 2 ≤ 1 / 2 :=
    (pow_le_pow_left₀ hr hu 2).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left hs (pow_nonneg hr 3)
  rw [show r ^ 3 * r ^ 2 = r ^ 5 by ring] at h
  linarith only [h, (sine_defect_cubic hr).1]

theorem penultimate_deficit {r : ℝ} (hr : 0 < r) (hu : r ≤ 7 / 10) :
    2 * (3 * r / 4 - Real.sin (3 * r / 4)) <
      (77 / 100) * ((r - Real.sin r) + (r / 2 - Real.sin (r / 2))) := by
  have ha := small_sine_deficit_lower hr.le hu
  have hb := small_sine_deficit_lower (r := r / 2)
    (by linarith only [hr]) (by linarith only [hu])
  have hc := (sine_defect_cubic (r := 3 * r / 4) (by linarith only [hr])).2
  rw [show (r / 2) ^ 3 = r ^ 3 / 8 by ring] at hb
  rw [show (3 * r / 4) ^ 3 = 27 * r ^ 3 / 64 by ring] at hc
  linarith only [ha, hb, hc, pow_pos hr 3]

end SteklovOdd
