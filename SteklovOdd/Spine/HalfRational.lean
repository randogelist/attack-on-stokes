import Spine.HalfScreen
import Spine.HalfMean
import Spine.BandContinuity

/-! A sufficient scalar condition at rational mass fractions. The two
strict inequalities remove the thresholds zero and the squared envelope. -/

namespace SteklovOdd

open Set

def RationalExcessBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ (v : ℕ → ℝ) (N : ℕ), 2 ≤ N →
    oddCosRecip r * halfCost v N < halfNormSq v N →
    oddCosRecip r * halfCost v N < halfEnvelope v N ^ 2 * (Real.pi * r) →
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) r d q ≤ oddCosRecip r * halfCost v N

theorem RationalExcessBound.all (h : RationalExcessBound) {r : ℚ}
    (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) r d q ≤ oddCosRecip r * halfCost v N := by
  rcases le_or_gt (halfNormSq v N) (oddCosRecip r * halfCost v N) with h₀ | h₀
  · exact ⟨0, 0, le_rfl, (excess_zero v N r).le.trans h₀⟩
  rcases le_or_gt (halfEnvelope v N ^ 2 * (Real.pi * r))
    (oddCosRecip r * halfCost v N) with h₁ | h₁
  · exact ⟨0, _, sq_nonneg _, (excess_envelope v N r).le.trans h₁⟩
  exact h r hr v N hN h₀ h₁

theorem HalfWeight.center_le_excess {w f : ℝ → ℝ} {t u : ℝ}
    (hw : HalfWeight w t) (ht : 0 < t) (hf : Continuous f)
    (hu : t ≤ u) (d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    halfMass w (fun x => f x - halfMean w f t) ≤ excessCost f u d q := by
  refine (hw.center_minimal ht hf d).trans ((hw.excess_le hf d q).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu Real.pi_pos.le) hq) le_rfl

theorem halfEstimate_of_rational {w : ℝ → ℝ} {t : ℝ} (h : RationalExcessBound)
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
    obtain ⟨d, q, hq, he⟩ := h.all hrt v hn
    have hb : B ≤ G r := (hw.center_le_excess ht.1 (continuous_halfSeries v N)
      hr.le d hq).trans he
    linarith only [(abs_lt.mp hm).2, hb]
  rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
  · exact ⟨0, by simp [halfSeries, halfCost, halfMass]⟩
  · exact halfEstimate_first hw ht v

end SteklovOdd
