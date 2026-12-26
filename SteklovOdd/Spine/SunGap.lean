import Spine.SunBalance
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Reflection across the gap. The hypotheses here are a single
unreflected integral equation and a quadratic bound. -/

namespace SteklovOdd

open Set Filter MeasureTheory

/-- Both jumps of the signed density have size τ. -/
def SunLogRow (d a τ k : ℝ) (z : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ l r, IntervalIntegrable (fun y => sunD x y * z y) volume l r) ∧
  k * z x = (∫ y in (0 : ℝ)..a, sunD x y * z y) +
    (∫ y in sunR d a..Real.pi, sunD x y * z y) +
    τ * (sunD x a + sunD x (sunR d a))

namespace SunArcTrace

variable {d a τ k : ℝ} {u z : ℝ → ℝ}

theorem reflected_ae (h : SunArcTrace d a τ u z)
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), P x) :
    ∀ᵐ x ∂sunGapMeasure d a, P x ∧ P (sunR d x) := by
  have he := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have hr := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
    (Real.pi+d)).quasiMeasurePreserving.ae he
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [he, hr] with x hx hx'
  intro hi
  have hd := h.gap
  have ha := h.separated
  have h₁ := hi.1
  have h₂ := hi.2
  exact ⟨hx ⟨by linarith, by linarith⟩, hx' ⟨by linarith, by linarith⟩⟩

theorem kernel_bounds (h : SunArcTrace d a τ u z) :
    ∀ᵐ x ∂sunGapMeasure d a, ∀ᵐ y ∂sunGapMeasure d a,
      0 ≤ sunC d x y ∧ sunC d x y ≤ sunD x y := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y := by
    have hh : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := Measure.ae_ne volume x
    exact hh.mono fun _ hy => Ne.symm hy
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
    ae_restrict_of_ae hn] with y hy hne
  have hd := h.gap
  have hax := hx.2.trans h.separated
  have hay := hy.2.trans h.separated
  have hdy := hd.trans hy.1
  refine ⟨(sunC_pos hd hx.1 hax hdy hay hne).le, ?_⟩
  have hr : 0 < sunD (sunR d x) y := by
    have h₁ := hx.1
    have h₂ := hx.2
    have h₃ := hy.2
    unfold sunR
    apply sunD_pos _ _ hdy _ _
    all_goals linarith
  exact sub_le_self _ hr.le

end SunArcTrace

#print axioms SunArcTrace.reflected_ae
#print axioms SunArcTrace.kernel_bounds

end SteklovOdd
