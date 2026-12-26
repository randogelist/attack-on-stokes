import Spine.CountableExcess
import Spine.CenterContinuity
import Spine.HalfReduction

/-! Limits are taken after optimizing the center for the actual weight.
No uniform bounds or convergence of the rational witnesses are needed. -/

namespace SteklovOdd

open Set Filter

theorem continuous_halfCost (N : ℕ) : Continuous (fun v : ℕ → ℝ => halfCost v N) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2))

theorem CountableExcessBound.real (h : CountableExcessBound)
    {w : ℝ → ℝ} {t : ℝ} {r : ℚ} {N : ℕ}
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (v : ℕ → ℝ) :
    centerMass w t N v ≤ oddCosRecip r * halfCost v N := by
  obtain ⟨a, ha, hl⟩ := finiteRatVec_limit N v
  let z := fun i => if i < N then v i else 0
  have hc : Continuous (centerMass w t N) := continuous_halfCenter hw N
  have hd : Continuous (fun y : ℕ → ℝ => oddCosRecip r * halfCost y N) :=
    continuous_const.mul (continuous_halfCost N)
  have he : centerMass w t N z ≤ oddCosRecip r * halfCost z N := by
    apply le_of_tendsto_of_tendsto ((hc.tendsto z).comp hl) ((hd.tendsto z).comp hl)
    exact Eventually.of_forall fun n => h.rational ht hw hr htr hn (a n) (ha n)
  simpa only [centerMass, z, halfSeries_truncate, halfCost_truncate] using he

theorem halfEstimate_of_countable {w : ℝ → ℝ} {t : ℝ} (h : CountableExcessBound)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight w t) : HalfEstimate w t := by
  intro v N
  by_cases hn : 2 ≤ N
  · let f := halfSeries v N
    let B := halfMass w (fun x => f x - halfMean w f t)
    let G := fun u => oddCosRecip u * halfCost v N
    have hc : ContinuousOn G (Ioo (0 : ℝ) 1) :=
      oddCosRecip_continuousOn_interior.mul continuousOn_const
    refine ⟨halfMean w f t, le_of_not_gt ?_⟩
    change G t < B → False
    intro hlt
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) (B - G t) (sub_pos.mpr hlt)
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min ht.2 (lt_add_of_pos_right t hδ))
    have hrt : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hr, (lt_min_iff.mp hr').1⟩
    have hm := hd hrt (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.le)]
      linarith only [(lt_min_iff.mp hr').2])
    rw [Real.dist_eq] at hm
    have hb : B ≤ G r := h.real ht.1 hw hrt hr.le hn v
    linarith only [(abs_lt.mp hm).2, hb]
  rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
  · exact ⟨0, by simp [halfSeries, halfCost, halfMass]⟩
  · exact halfEstimate_first hw ht v

theorem mirrorInequality_of_countable (h : CountableExcessBound)
    {Γ : Set ℝ} (hm : MeasurableSet Γ) : MirrorInequality Γ :=
  mirrorInequality_of_interiorHalfEstimate
    (fun _ ht _ hw => halfEstimate_of_countable h ht hw) hm

end SteklovOdd
