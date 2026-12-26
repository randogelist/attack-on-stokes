import Spine.SunKernel
import Spine.SunNegative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A zero-mean trace on unequal antipodal arcs cannot have the ordered
derivatives forced by reflection in the midpoint of the gap. -/

namespace SteklovOdd

open Set Filter MeasureTheory

/-- The right endpoint of the positive tail is a, the other tail starts
at π+d-a. For unequal tails d is the positive difference of half-widths. -/
structure SunArcTrace (d a τ : ℝ) (u z : ℝ → ℝ) : Prop where
  gap : 0 < d
  width : d < a
  separated : a < (Real.pi+d)/2
  threshold : 0 < τ
  continuous : Continuous u
  monotone : AntitoneOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (sunR d a) = -τ
  mean : (∫ x in (0 : ℝ)..a, u x) + (∫ x in sunR d a..Real.pi, u x) = 0
  integrable : ∀ l r, IntervalIntegrable z volume l r
  primitive : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
    (∫ x in l..r, z x) = u l - u r

noncomputable def sunGapMeasure (d a : ℝ) : Measure ℝ := volume.restrict (Ioo d a)

noncomputable def sunSlopeDiff (d : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ := z x - z (sunR d x)

namespace SunArcTrace

variable {d a τ : ℝ} {u z : ℝ → ℝ}

theorem paired_nonneg (h : SunArcTrace d a τ u z)
    (hq : ∀ᵐ x ∂sunGapMeasure d a, 0 ≤ sunSlopeDiff d z x)
    {x : ℝ} (hx : x ∈ Icc d a) : 0 ≤ u x + u (sunR d x) := by
  have ha := h.separated
  have hd := h.width
  have hx₀ := h.gap.le.trans hx.1
  have haπ : a < Real.pi := by linarith
  have hi : IntervalIntegrable (fun y => z (sunR d y)) volume x a := by
    have hh := (h.integrable (Real.pi+d-x) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
    rw [sub_sub_cancel, sub_sub_cancel] at hh
    exact hh
  have hn : 0 ≤ ∫ y in x..a, sunSlopeDiff d z y := by
    rw [intervalIntegral.integral_of_le hx.2, ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo hx.1 le_rfl) hq)
  unfold sunSlopeDiff at hn
  rw [intervalIntegral.integral_sub (h.integrable x a) hi] at hn
  unfold sunR at hn
  rw [intervalIntegral.integral_comp_sub_left, h.primitive x a hx₀ hx.2 haπ.le,
    h.primitive (Real.pi+d-a) (Real.pi+d-x) (by linarith [h.gap])
      (sub_le_sub_left hx.2 _) (by linarith [hx.1])] at hn
  change 0 ≤ (u x - u a) - (u (sunR d a) - u (sunR d x)) at hn
  rw [h.left, h.right] at hn
  linarith only [hn]

theorem impossible_of_slope (h : SunArcTrace d a τ u z)
    (hq : ∀ᵐ x ∂sunGapMeasure d a, 0 ≤ sunSlopeDiff d z x) : False := by
  have hc := h.continuous
  have hd := h.gap
  have ha := h.width
  have haπ : a < Real.pi := by linarith [h.separated]
  have hp : 0 < ∫ x in (0 : ℝ)..d, u x := by
    have hl := intervalIntegral.integral_mono_on (μ := volume) hd.le
      (f := fun _ => τ) intervalIntegrable_const (hc.intervalIntegrable _ _)
      (fun x hx => h.left.ge.trans (h.monotone ⟨hx.1, hx.2.trans (ha.trans haπ).le⟩
        ⟨(hd.trans ha).le, haπ.le⟩ (hx.2.trans ha.le)))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl
    exact (mul_pos hd h.threshold).trans_le hl
  have hi : Continuous (fun x => u (Real.pi+d-x)) := hc.comp (continuous_const.sub continuous_id)
  have hn : 0 ≤ ∫ x in d..a, u x + u (Real.pi+d-x) := by
    exact intervalIntegral.integral_nonneg ha.le (fun _ hx => h.paired_nonneg hq hx)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right] at hn
  have he := h.mean
  unfold sunR at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d a)] at he
  linarith only [he, hn, hp]

end SunArcTrace

#print axioms SunArcTrace.impossible_of_slope

end SteklovOdd
