import Spine.SineCubic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Isolating the three positive seventh-angle sines by a shifted cubic. -/

namespace SteklovOdd

private noncomputable def shift7 (s : ℝ) : ℝ := 12 * s ^ 2 - 7
private noncomputable def cubic7 (x : ℝ) : ℝ := x ^ 3 - 21 * x + 7

private theorem seventh_root {t : ℝ} (ht : 0 < Real.sin t) (hz : Real.sin (7 * t) = 0) :
    cubic7 (shift7 (Real.sin t)) = 0 := by
  have h : Real.cos (2 * (2 * (2 * t))) = Real.cos (3 * (2 * t)) := by
    rw [show 2 * (2 * (2 * t)) = 7 * t + t by ring,
      show 3 * (2 * t) = 7 * t - t by ring, Real.cos_add, Real.cos_sub, hz,
      zero_mul, sub_zero, add_zero]
  rw [Real.cos_two_mul (2 * (2 * t)), Real.cos_two_mul (2 * t),
    Real.cos_three_mul (2 * t), Real.cos_two_mul_eq_one_sub t] at h
  have he : Real.sin t ^ 2 * cubic7 (shift7 (Real.sin t)) = 0 := by
    unfold cubic7 shift7
    ring_nf at h ⊢
    linarith only [h]
  exact (mul_eq_zero.mp he).resolve_left (pow_pos ht 2).ne'

private theorem cubic7_diff (x y : ℝ) :
    cubic7 y - cubic7 x = (y - x) * (x ^ 2 + x * y + y ^ 2 - 21) := by
  unfold cubic7
  ring

private theorem cubic7_left : MonotoneOn cubic7 (Set.Iic (-3)) := by
  intro x hx y hy hxy
  change x ≤ -3 at hx
  change y ≤ -3 at hy
  rw [← sub_nonneg, cubic7_diff]
  apply mul_nonneg (sub_nonneg.mpr hxy)
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [hx, hy, hp, sq_nonneg (x + 3), sq_nonneg (y + 3)]

private theorem cubic7_middle : MonotoneOn (fun x => -cubic7 x) (Set.Icc (-2) 2) := by
  intro x hx y hy hxy
  change -cubic7 x ≤ -cubic7 y
  rw [neg_le_neg_iff, ← sub_nonpos, cubic7_diff]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
  have ha := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hb := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
  nlinarith only [ha, hb, sq_nonneg (x - y)]

private theorem cubic7_right : MonotoneOn cubic7 (Set.Ici 3) := by
  intro x hx y hy hxy
  change 3 ≤ x at hx
  change 3 ≤ y at hy
  rw [← sub_nonneg, cubic7_diff]
  apply mul_nonneg (sub_nonneg.mpr hxy)
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [hx, hy, hp, sq_nonneg (x - 3), sq_nonneg (y - 3)]

private theorem seventh_isolate {f : ℝ → ℝ} {I : Set ℝ} {s l u : ℝ}
    (hm : MonotoneOn f I) (hs : 0 < s) (hI : shift7 s ∈ I) (hz : f (shift7 s) = 0)
    (hu : 0 ≤ u) (hlI : shift7 l ∈ I) (huI : shift7 u ∈ I)
    (hl : f (shift7 l) < 0) (hh : 0 < f (shift7 u)) : l ≤ s ∧ s ≤ u := by
  have hshift {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : shift7 a ≤ shift7 b := by
    unfold shift7
    linarith only [pow_le_pow_left₀ ha hab 2]
  constructor
  · apply le_of_not_gt
    intro h
    have he := hm hI hlI (hshift hs.le h.le)
    linarith only [he, hz, hl]
  · apply le_of_not_gt
    intro h
    have he := hm huI hI (hshift hu h.le)
    linarith only [he, hz, hh]

private theorem seventh_middle_region {t : ℝ} (hl : 4 / 5 ≤ t) (hu : t ≤ 9 / 10) :
    shift7 (Real.sin t) ∈ Set.Icc (-2) 2 := by
  have ht : 0 ≤ t := by linarith only [hl]
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hl 3
  have hb := pow_le_pow_left₀ ht hu 3
  have hc := pow_le_pow_left₀ ht hu 5
  have hs : 2 / 3 ≤ Real.sin t := by
    linarith only [hl, hb, (sine_defect_cubic ht).2]
  have ht' : Real.sin t ≤ 5 / 6 := by
    linarith only [hu, ha, hc, (sine_defect_cubic ht).1]
  have hs₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hs 2
  have ht₂ := pow_le_pow_left₀ (show 0 ≤ Real.sin t by linarith only [hs]) ht' 2
  unfold shift7
  constructor <;> linarith only [hs₂, ht₂]

theorem seventh_sines :
    (433883 / 1000000 ≤ Real.sin (Real.pi / 7) ∧ Real.sin (Real.pi / 7) ≤ 433884 / 1000000) ∧
    (781831 / 1000000 ≤ Real.sin (2 * Real.pi / 7) ∧
      Real.sin (2 * Real.pi / 7) ≤ 781832 / 1000000) ∧
    (974927 / 1000000 ≤ Real.sin (3 * Real.pi / 7) ∧
      Real.sin (3 * Real.pi / 7) ≤ 974928 / 1000000) := by
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hp₀ := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have hs : 0 < Real.sin (Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hz := seventh_root hs (by rw [show 7 * (Real.pi / 7) = Real.pi by ring, Real.sin_pi])
    have hu : Real.sin (Real.pi / 7) ≤ 1 / 2 := by
      linarith only [hp, Real.sin_le (x := Real.pi / 7) (by linarith)]
    have hI : shift7 (Real.sin (Real.pi / 7)) ∈ Set.Iic (-3) := by
      change 12 * Real.sin (Real.pi / 7) ^ 2 - 7 ≤ -3
      linarith only [pow_le_pow_left₀ hs.le hu 2]
    apply seventh_isolate cubic7_left hs hI hz <;> norm_num [Set.mem_Iic, shift7, cubic7]
  · have hs : 0 < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hz := seventh_root hs (by
      rw [show 7 * (2 * Real.pi / 7) = Real.pi + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi, neg_zero])
    have hI := seventh_middle_region (t := 2 * Real.pi / 7)
      (by linarith only [Real.pi_gt_three]) (by linarith only [hp])
    apply seventh_isolate cubic7_middle hs hI (neg_eq_zero.mpr hz) <;>
      norm_num [Set.mem_Icc, shift7, cubic7]
  · have hs : 0 < Real.sin (3 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hz := seventh_root hs (by
      rw [show 7 * (3 * Real.pi / 7) = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
        Real.sin_pi])
    have hl : 11 / 12 ≤ Real.sin (3 * Real.pi / 7) := by
      rw [show 3 * Real.pi / 7 = Real.pi / 2 - Real.pi / 14 by ring, Real.sin_pi_div_two_sub]
      have hsq := pow_le_pow_left₀ (show 0 ≤ Real.pi / 14 by linarith)
        (show Real.pi / 14 ≤ 1 / 4 by linarith) 2
      linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := Real.pi / 14)]
    have hI : shift7 (Real.sin (3 * Real.pi / 7)) ∈ Set.Ici 3 := by
      change 3 ≤ 12 * Real.sin (3 * Real.pi / 7) ^ 2 - 7
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 12) hl 2]
    apply seventh_isolate cubic7_right hs hI hz <;> norm_num [Set.mem_Ici, shift7, cubic7]

end SteklovOdd
