import Spine.MixedTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fold the two-mode cost about π/2 and subtract the first cosine cost
and the full second cosine square. The remaining positive contribution
is confined to a narrow interval in the variable cos² x. -/

namespace SteklovOdd

noncomputable def pairClip (b q x : ℝ) : ℝ :=
  max ((Real.cos x + b * Real.cos (2 * x)) ^ 2 - q) 0 +
  max ((Real.cos x - b * Real.cos (2 * x)) ^ 2 - q) 0

noncomputable def pairCross (b q x : ℝ) : ℝ :=
  pairClip b q x - pairClip 0 q x - 2 * (b * Real.cos (2 * x)) ^ 2

theorem continuous_pairClip (b q : ℝ) : Continuous (pairClip b q) := by
  have h : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ((((Real.continuous_cos.add h).pow 2).sub continuous_const).max continuous_const).add
    ((((Real.continuous_cos.sub h).pow 2).sub continuous_const).max continuous_const)

theorem continuous_pairCross (b q : ℝ) : Continuous (pairCross b q) := by
  have h : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ((continuous_pairClip b q).sub (continuous_pairClip 0 q)).sub
    (continuous_const.mul (h.pow 2))

private theorem pairCross_algebra {y h q R : ℝ} (hR : 0 ≤ R)
    (hd : |2 * y * h| ≤ |y ^ 2 - q| + R) :
    max ((y + h) ^ 2 - q) 0 + max ((y - h) ^ 2 - q) 0 -
      (max (y ^ 2 - q) 0 + max (y ^ 2 - q) 0) - 2 * h ^ 2 ≤ R := by
  have ha : |y ^ 2 - q| = 2 * max (y ^ 2 - q) 0 - (y ^ 2 - q) := by
    rcases le_total 0 (y ^ 2 - q) with he | he
    · rw [abs_of_nonneg he, max_eq_left he]
      ring
    · rw [abs_of_nonpos he, max_eq_right he]
      ring
  rw [ha, abs_le] at hd
  have hu := le_max_left (y ^ 2 - q) 0
  have hl := le_max_right (y ^ 2 - q) 0
  rcases le_total 0 ((y + h) ^ 2 - q) with hp | hp <;>
    rcases le_total 0 ((y - h) ^ 2 - q) with hm | hm
  · rw [max_eq_left hp, max_eq_left hm]
    linarith only [hu, hR]
  · rw [max_eq_left hp, max_eq_right hm]
    linarith only [hd.2, sq_nonneg h]
  · rw [max_eq_right hp, max_eq_left hm]
    linarith only [hd.1, sq_nonneg h]
  · rw [max_eq_right hp, max_eq_right hm]
    linarith only [hl, sq_nonneg h, hR]

private theorem pairCross_high {x b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq : q ≤ 2 / 5)
    (hx : 1 / 2 ≤ Real.cos x ^ 2) : pairCross b q x ≤ 0 := by
  have hr : 0 ≤ 2 * Real.cos x ^ 2 - 1 := by linarith only [hx]
  have hu : 2 * Real.cos x ^ 2 - 1 ≤ 1 := by
    rw [← Real.cos_two_mul]
    exact Real.cos_le_one _
  have hp (d : ℝ) (hd : d ^ 2 ≤ 1 / 10) :
      0 ≤ (Real.cos x + d * Real.cos (2 * x)) ^ 2 - q := by
    rw [Real.cos_two_mul]
    linarith only [mul_nonneg hr (sq_nonneg (1 + 2 * d * Real.cos x)),
      mul_le_of_le_one_left (sq_nonneg d) hu, hd, hq]
  have hm := hp (-b) (by rwa [neg_sq])
  rw [neg_mul, ← sub_eq_add_neg] at hm
  have h₀ : 0 ≤ Real.cos x ^ 2 - q := by linarith only [hx, hq]
  simp only [pairCross, pairClip, zero_mul, add_zero, sub_zero, max_eq_left (hp b hb),
    max_eq_left hm, max_eq_left h₀]
  exact le_of_eq (by ring)

private theorem pairCross_low {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hy : Real.cos x ^ 2 ≤ 1 / 2) (b : ℝ) :
    |2 * Real.cos x * (b * Real.cos (2 * x))| ≤ 3 / 5 * |b| ∧
    |2 * Real.cos x * (b * Real.cos (2 * x))| ≤ |b| * Real.sin (2 * x) := by
  have hc := Real.cos_nonneg_of_mem_Icc
    (show x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hx.1, hx.2⟩)
  have hz : Real.cos (2 * x) ≤ 0 := by rw [Real.cos_two_mul]; linarith only [hy]
  have he : |2 * Real.cos x * (b * Real.cos (2 * x))| =
      (2 * Real.cos x * (1 - 2 * Real.cos x ^ 2)) * |b| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hc), abs_mul,
      abs_of_nonpos hz, Real.cos_two_mul]
    ring
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := mul_nonneg (sq_nonneg (Real.cos x - 2 / 5))
      (show 0 ≤ Real.cos x + 4 / 5 by linarith only [hc])
    linarith only [h, Real.cos_le_one x]
  · have hs := Real.sin_nonneg_of_mem_Icc
      (show x ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩)
    have h : 1 - 2 * Real.cos x ^ 2 ≤ Real.sin x := by
      linarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x),
        mul_le_of_le_one_right hs (Real.sin_le_one x)]
    rw [mul_comm |b|, Real.sin_two_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h hc]

theorem pairCross_control {b q x : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq : q ≤ 2 / 5)
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    pairCross b q x ≤ |b| * Real.sin (2 * x) ∧
    (3 / 5 * |b| ≤ |Real.cos x ^ 2 - q| → pairCross b q x ≤ 0) := by
  have hs : 0 ≤ |b| * Real.sin (2 * x) :=
    mul_nonneg (abs_nonneg _) (Real.sin_nonneg_of_mem_Icc
      ⟨mul_nonneg zero_le_two hx.1, by linarith only [hx.2]⟩)
  rcases le_total (1 / 2 : ℝ) (Real.cos x ^ 2) with hy | hy
  · exact ⟨(pairCross_high hb hq hy).trans hs, fun _ => pairCross_high hb hq hy⟩
  have h := pairCross_low hx hy b
  simp only [pairCross, pairClip, zero_mul, add_zero, sub_zero]
  constructor
  · exact pairCross_algebra hs (h.2.trans (le_add_of_nonneg_left (abs_nonneg _)))
  · intro hu
    exact pairCross_algebra le_rfl ((h.1.trans hu).trans (le_add_of_nonneg_right le_rfl))

end SteklovOdd
