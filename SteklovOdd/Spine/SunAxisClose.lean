import Spine.SunAxisDrop
import Spine.SunAxisRow

/-! No absolute continuity is assumed. The interval primitive identifies
the Stieltjes measure, so the log equation uses its ordinary density. -/

namespace SteklovOdd

open Set MeasureTheory

theorem SunAxisProfile.toArcEquations {a b τ k c : ℝ} {u : ℝ → ℝ}
    (h : SunAxisProfile a b τ k c u) : ∃ z, SunArcEquations (a-b) a τ k u z := by
  obtain ⟨μ, hlf, hatom, hd⟩ := sun_drop_exists h.continuous h.monotone.antitoneOn
  have ha : a ∈ Ioo (0:ℝ) Real.pi :=
    ⟨h.width.trans_le h.order, by linarith only [h.width, h.separated]⟩
  have hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi :=
    ⟨by linarith only [ha.1, h.separated], by linarith only [h.width]⟩
  have hi := sunDropSlope_integrable μ a b τ k
  have hn := sunDropSlope_nonneg μ ha hb h.threshold h.scale
  have hp := h.slope_primitive hd
  exact ⟨sunDropSlope μ a b τ k, h.equations (fun _ _ => hi.intervalIntegrable) hp
    (ae_restrict_of_ae hn) (hd.rows ha hb h.scale hi hn hp)⟩

#print axioms SunAxisProfile.toArcEquations

end SteklovOdd
