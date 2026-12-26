import Spine.ConeDefs

/-! Reflection across the bisector of two sample points compares the
folded integral at those points. This works for signed decreasing kernels. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def foldEval (k : ℝ → ℝ) (w : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (k |x - y| + k |x + y|) * w y

theorem foldEval_unfold {k : ℝ → ℝ} (hk : Continuous k) (w : C(ℝ, ℝ)) (x : ℝ) :
    foldEval k w x = ∫ y in (-1 : ℝ)..1, k |x - y| * w |y| := by
  let f (y : ℝ) := k |x - y| * w |y|
  have hf : Continuous f :=
    (hk.comp (continuous_const.sub continuous_id).abs).mul (w.continuous.comp continuous_abs)
  have he : (∫ y in (0 : ℝ)..1, f (-y)) = ∫ y in (-1 : ℝ)..0, f y := by
    rw [intervalIntegral.integral_comp_neg f, neg_zero]
  have hc : Continuous (fun y => f (-y)) := hf.comp continuous_neg
  change _ = ∫ y in (-1 : ℝ)..1, f y
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _), ← he,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp only [f, sub_neg_eq_add, abs_neg, abs_of_nonneg hy.1, add_mul, add_comm]

private theorem reflection_integral {f : ℝ → ℝ} (hf : Continuous f)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hl : ∀ y ∈ Icc (-1 : ℝ) (2 * m - 1), 0 ≤ f y)
    (hr : ∀ y ∈ Icc (2 * m - 1) m, 0 ≤ f y + f (2 * m - y)) :
    0 ≤ ∫ y in (-1 : ℝ)..1, f y := by
  have hc : Continuous (fun y => f (2 * m - y)) := hf.comp (continuous_const.sub continuous_id)
  have hp := intervalIntegral.integral_nonneg (μ := volume) (by linarith only [hm.2] : 2 * m - 1 ≤ m)
    (f := fun y => f y + f (2 * m - y)) hr
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left f, show 2 * m - m = m by ring,
    show 2 * m - (2 * m - 1) = 1 by ring,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ (2 * m - 1)) (hf.intervalIntegrable _ _)]
  exact add_nonneg (intervalIntegral.integral_nonneg (by linarith only [hm.1]) hl) hp

private theorem abs_unit_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : |x - y| ∈ Icc (0 : ℝ) 2 := by
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩

/-- No differentiability of the input profile or kernel is needed. -/
theorem foldEval_antitone {k : ℝ → ℝ} (hk : Continuous k)
    (hd : AntitoneOn k (Icc (0 : ℝ) 2)) {w : C(ℝ, ℝ)} (hw : Falling w) :
    AntitoneOn (foldEval k w) (Icc (0 : ℝ) 1) := by
  intro x hx z hz hxz
  let m := (x + z) / 2
  have hm : m ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold m; linarith [hx.1, hz.1], by unfold m; linarith [hx.2, hz.2]⟩
  let g (t y : ℝ) := k |t - y| * w |y|
  have hg (t : ℝ) : Continuous (g t) :=
    (hk.comp (continuous_const.sub continuous_id).abs).mul (w.continuous.comp continuous_abs)
  have hc : Continuous (fun y => g x y - g z y) := (hg x).sub (hg z)
  have hleft (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) m) : k |z - y| ≤ k |x - y| := by
    have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, hy.2.trans hm.2⟩
    apply hd (abs_unit_sub hx hy') (abs_unit_sub hz hy')
    have h : 2 * y ≤ x + z := by have := hy.2; unfold m at this; linarith only [this]
    rw [abs_of_nonneg (by linarith only [hxz, h] : 0 ≤ z - y), abs_le]
    constructor <;> linarith only [hxz, h]
  rw [foldEval_unfold hk, foldEval_unfold hk, ← sub_nonneg]
  change 0 ≤ (∫ y in (-1 : ℝ)..1, g x y) - ∫ y in (-1 : ℝ)..1, g z y
  rw [← intervalIntegral.integral_sub ((hg x).intervalIntegrable _ _) ((hg z).intervalIntegrable _ _)]
  apply reflection_integral hc hm
  · intro y hy
    have h : y ≤ m := by linarith only [hm.2, hy.2]
    have ha : |y| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨hy.1, h.trans hm.2⟩⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hleft y ⟨hy.1, h⟩) (hw.1 _ ha))
  · intro y hy
    have hl : -1 ≤ y := by linarith only [hm.1, hy.1]
    have ha : |y| ≤ 2 * m - y := abs_le.mpr
      ⟨by linarith only [hm.1], by linarith only [hy.2]⟩
    have hb : 2 * m - y ∈ Icc (0 : ℝ) 1 :=
      ⟨(abs_nonneg _).trans ha, by linarith only [hy.1]⟩
    have hw' := hw.2 ⟨abs_nonneg _, ha.trans hb.2⟩ hb ha
    have hp := mul_nonneg (sub_nonneg.mpr (hleft y ⟨hl, hy.2⟩)) (sub_nonneg.mpr hw')
    unfold g
    rw [show x - (2 * m - y) = -(z - y) by unfold m; ring,
        show z - (2 * m - y) = -(x - y) by unfold m; ring,
        abs_neg, abs_neg, abs_of_nonneg hb.1]
    linarith only [hp]

end SteklovOdd
