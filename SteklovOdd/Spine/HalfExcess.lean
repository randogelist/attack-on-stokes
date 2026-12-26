import Spine.HalfFirst

/-! A sufficient bound involving only continuous functions. The center
and threshold are chosen independently of the measurable density. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def excessCost (f : ℝ → ℝ) (t d q : ℝ) : ℝ :=
  q * (Real.pi * t) + ∫ x in (0 : ℝ)..Real.pi, max ((f x - d)^2 - q) 0

theorem HalfWeight.excess_le {w f : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (hf : Continuous f) (d q : ℝ) :
    halfMass w (fun x => f x - d) ≤ excessCost f t d q := by
  have hc : Continuous (fun x => f x - d) := hf.sub continuous_const
  have hp : Continuous (fun x => max ((f x - d)^2 - q) 0) :=
    ((hc.pow 2).sub continuous_const).max continuous_const
  rw [halfMass, excessCost, ← hw.mass, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hw.integrable.const_mul q) (hp.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (hw.sq_int hc)
    ((hw.integrable.const_mul q).add (hp.intervalIntegrable _ _)) ?_
  intro x hx
  have ht := (mul_le_mul_of_nonneg_left (le_max_left ((f x - d)^2 - q) 0)
    (hw.bounds x hx).1).trans (mul_le_of_le_one_left (le_max_right _ _) (hw.bounds x hx).2)
  linarith only [ht]

/-- Every variable here is a scalar or a finite list of cosine coefficients.
Only the entries of v with i < N are used. -/
def HalfExcessBound : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (v : ℕ → ℝ) (N : ℕ), 2 ≤ N →
    ∃ d q : ℝ, excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N

theorem halfEstimate_of_excess (h : HalfExcessBound) {w : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight w t) : HalfEstimate w t := by
  intro v N
  by_cases hn : 2 ≤ N
  · obtain ⟨d, q, hq⟩ := h t ht v N hn
    exact ⟨d, (hw.excess_le (continuous_halfSeries v N) d q).trans hq⟩
  rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
  · exact ⟨0, by simp [halfSeries, halfCost, halfMass]⟩
  · exact halfEstimate_first hw ht v

end SteklovOdd
