import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Affine reparametrization of an angular sector followed by even reflection. -/

namespace SteklovOdd

open MeasureTheory

/-- The two halves of the circle both traverse the same sector. -/
noncomputable def mirrorArg (a b t : ℝ) : ℝ :=
  a + ((b - a) / Real.pi) * |t|

private theorem mirror_halves {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f (mirrorArg a b t)) volume (-Real.pi) 0 ∧
      IntervalIntegrable (fun t => f (mirrorArg a b t)) volume 0 Real.pi := by
  let c := (b - a) / Real.pi
  have hc : 0 < c := div_pos (sub_pos.mpr hab) Real.pi_pos
  have he : (b - a) / c = Real.pi :=
    (div_eq_iff hc.ne').mpr (mul_div_cancel₀ (b - a) Real.pi_pos.ne').symm
  have hi := (hf.comp_add_left a).comp_mul_left (c := c)
  rw [sub_self, zero_div, he] at hi
  have hp : IntervalIntegrable (fun t => f (mirrorArg a b t)) volume 0 Real.pi := by
    apply hi.congr_uIoo
    rw [Set.uIoo_of_le Real.pi_pos.le]
    intro t ht
    change f (a + c * t) = f (a + c * |t|)
    rw [abs_of_nonneg ht.1.le]
  refine ⟨?_, hp⟩
  simpa only [neg_one_mul, div_neg, div_one, neg_zero, mirrorArg, abs_neg] using
    hp.symm.comp_mul_left (c := (-1 : ℝ))

theorem intervalIntegrable_mirrorArg {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f (mirrorArg a b t)) volume (-Real.pi) Real.pi :=
  let h := mirror_halves hab f hf
  h.1.trans h.2

/-- Reflection doubles the contribution of the affine pullback. This is
valid for discontinuous weights, including indicators of measurable arcs. -/
theorem integral_mirrorArg {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in -Real.pi..Real.pi, f (mirrorArg a b t)) =
      (2 * Real.pi / (b - a)) * (∫ x in a..b, f x) := by
  obtain ⟨hn, hp⟩ := mirror_halves hab f (hf a b)
  have he : (∫ t in -Real.pi..(0 : ℝ), f (mirrorArg a b t)) =
      ∫ t in (0 : ℝ)..Real.pi, f (mirrorArg a b t) := by
    simpa only [mirrorArg, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun t => f (mirrorArg a b t))
        (a := 0) (b := Real.pi)).symm
  have hpos : (∫ t in (0 : ℝ)..Real.pi, f (mirrorArg a b t)) =
      (Real.pi / (b - a)) * (∫ x in a..b, f x) := by
    calc
      _ = ∫ t in (0 : ℝ)..Real.pi, f (a + ((b - a) / Real.pi) * t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
        intro t ht
        simp only [mirrorArg, abs_of_nonneg ht.1.le]
      _ = _ := by
        have hc := div_pos (sub_pos.mpr hab) Real.pi_pos
        rw [intervalIntegral.integral_comp_add_mul f hc.ne' a, mul_zero, add_zero,
          div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b - a), sub_add_cancel,
          inv_div, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hn hp, he, hpos,
    ← two_mul, ← mul_assoc, ← mul_div_assoc]

end SteklovOdd
