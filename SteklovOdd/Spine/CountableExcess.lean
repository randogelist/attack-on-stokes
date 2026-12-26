import Spine.CenterScale
import Spine.TraceScreen
import Spine.RationalVectors

/-! A countable sufficient test. Only the first coefficient is fixed.
Every accuracy request allows a new rational center and threshold. -/

namespace SteklovOdd

open Set

def CountableExcessBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 2 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → UnresolvedTrace r (finiteRatVec N u) N →
    ∀ ε : ℚ, 0 < ε → ∃ d q : ℚ, 0 ≤ q ∧
      excessCost (halfSeries (finiteRatVec N u) N) r d q ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N + ε

noncomputable def centerMass (w : ℝ → ℝ) (t : ℝ) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t)

variable {w : ℝ → ℝ} {t : ℝ} {r : ℚ} {N : ℕ}

theorem CountableExcessBound.unit (h : CountableExcessBound)
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (u : Fin N → ℚ) (hu : finiteRatVec N u 0 = 1) :
    centerMass w t N (finiteRatVec N u) ≤ oddCosRecip r * halfCost (finiteRatVec N u) N := by
  let v := finiteRatVec N u
  have hf := continuous_halfSeries v N
  by_cases hs : UnresolvedTrace r v N
  · apply le_of_not_gt
    intro hg
    obtain ⟨ε, hε, hε'⟩ := exists_rat_btwn (sub_pos.mpr hg)
    obtain ⟨d, q, hq, he⟩ := h r hr N hn u hu hs ε (Rat.cast_pos.mp hε)
    have hl : centerMass w t N (finiteRatVec N u) ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N + ε :=
      (hw.center_le_excess ht hf htr d (Rat.cast_nonneg.mpr hq)).trans he
    linarith only [hl, hε']
  obtain ⟨d, q, hq, he⟩ := excess_of_screened hr v N hs
  exact (hw.center_le_excess ht hf htr d hq).trans he

theorem CountableExcessBound.rational (h : CountableExcessBound)
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (u : Fin N → ℚ) (hu : ∀ i, u i ≠ 0) :
    centerMass w t N (finiteRatVec N u) ≤ oddCosRecip r * halfCost (finiteRatVec N u) N := by
  let j : Fin N := ⟨0, by omega⟩
  let a := u j
  let z : Fin N → ℚ := fun i => u i / a
  have ha : a ≠ 0 := hu j
  have hz : finiteRatVec N z 0 = 1 := by
    rw [finiteRatVec, dif_pos (show 0 < N by omega)]
    change ((a / a : ℚ) : ℝ) = 1
    rw [div_self ha, Rat.cast_one]
  have hv : finiteRatVec N u = fun i => (a : ℝ) * finiteRatVec N z i := by
    funext i
    by_cases hi : i < N
    · simp only [finiteRatVec, dif_pos hi, z, Rat.cast_div]
      rw [mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr ha)]
    simp only [finiteRatVec, dif_neg hi, mul_zero]
  have hb := h.unit ht hw hr htr hn z hz
  rw [hv, centerMass, halfCenter_scale, halfCost_scale, mul_left_comm (oddCosRecip r)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end SteklovOdd
