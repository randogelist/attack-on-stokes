import Spine.SineCubic
import Spine.EndpointChord
import Mathlib.Analysis.Real.Pi.Bounds

/-! Cubic estimates for separated angles and their midpoint, including the case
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

theorem small_sine_deficit_lower {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 7 / 10) :
    (39 / 40) * (r ^ 3 / 6) ≤ r - Real.sin r := by
  have hs : r ^ 2 ≤ 1 / 2 :=
    (pow_le_pow_left₀ hr hu 2).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left hs (pow_nonneg hr 3)
  rw [show r ^ 3 * r ^ 2 = r ^ 5 by ring] at h
  linarith only [h, (sine_defect_cubic hr).1]

theorem edge_deficit_margin {r s : ℝ} (hr : 0 < r) (hu : r ≤ 7 / 10) (hs : 0 ≤ s)
    (hsep : 2 * s ≤ r) :
    2 * ((r + s) / 2 - Real.sin ((r + s) / 2)) + r ^ 3 / 8000 ≤
      (77 / 100) * ((r - Real.sin r) + (s - Real.sin s)) := by
  have hcube : (r + s) ^ 3 ≤ 3 * (r ^ 3 + s ^ 3) := by
    rw [← sub_nonneg, show 3 * (r ^ 3 + s ^ 3) - (r + s) ^ 3 =
      (r - 2 * s) * (2 * r - s) * (r + s) by ring]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hsep) (by linarith only [hr, hsep]))
      (add_nonneg hr.le hs)
  have ha := small_sine_deficit_lower hr.le hu
  have hb := small_sine_deficit_lower hs (by linarith only [hsep, hu])
  have hc := (sine_defect_cubic (r := (r + s) / 2) (by linarith only [hr, hs])).2
  rw [show ((r + s) / 2) ^ 3 = (r + s) ^ 3 / 8 by ring] at hc
  linarith only [ha, hb, hc, hcube, pow_nonneg hs 3]

theorem edge_deficit {r s : ℝ} (hr : 0 < r) (hu : r ≤ 7 / 10) (hs : 0 ≤ s)
    (hsep : 2 * s ≤ r) :
    2 * ((r + s) / 2 - Real.sin ((r + s) / 2)) <
      (77 / 100) * ((r - Real.sin r) + (s - Real.sin s)) := by
  linarith only [edge_deficit_margin hr hu hs hsep, pow_pos hr 3]

theorem penultimate_deficit {r : ℝ} (hr : 0 < r) (hu : r ≤ 7 / 10) :
    2 * (3 * r / 4 - Real.sin (3 * r / 4)) <
      (77 / 100) * ((r - Real.sin r) + (r / 2 - Real.sin (r / 2))) := by
  rw [show 3 * r / 4 = (r + r / 2) / 2 by ring]
  exact edge_deficit (s := r / 2) hr hu (by linarith only [hr]) (by linarith)

end SteklovOdd
