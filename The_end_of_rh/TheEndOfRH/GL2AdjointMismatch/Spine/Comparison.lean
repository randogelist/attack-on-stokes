import TheEndOfRH.GL2AdjointMismatch.Spine.Moments
import TheEndOfRH.GL2AdjointMismatch.Spine.Limit

/-! The cubic minorant is applied before the higher powers are discarded. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace GL2Mismatch

/-- BX03. The bound is attained by the scalar pair (3,0). -/
theorem cubic_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 * (9 - 2 * (x + y)) ≤ 27 := by
  by_cases hz : 0 ≤ 9 - 2 * (x + y)
  · have hb : (x - y) ^ 2 ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx hy]
    refine (mul_le_mul_of_nonneg_right hb hz).trans ?_
    have h := mul_nonneg (sq_nonneg (x + y - 3))
      (show 0 ≤ 2 * (x + y) + 3 by linarith)
    linarith only [h]
  · have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x - y)) (lt_of_not_ge hz).le
    exact hn.trans (by norm_num)

private theorem local_comparison (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (A B : Prop) [Decidable A] [Decidable B] (h : x ≠ y → A ∨ B) :
    3 * (w * (x - y) ^ 2) - 2 * (w * ((x - y) ^ 2 * (x + y - 3))) ≤
      27 * ((if A then w else 0) + (if B then w else 0)) := by
  have ha : 0 ≤ (if A then w else 0) := by
    split
    · exact hw
    · exact le_rfl
  have hb : 0 ≤ (if B then w else 0) := by
    split
    · exact hw
    · exact le_rfl
  by_cases he : x = y
  · simp only [he, sub_self, sq, zero_mul, mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg ha hb)
  have he' : w ≤ (if A then w else 0) + (if B then w else 0) := by
    rcases h he with hA | hB
    · rw [if_pos hA]
      exact le_add_of_nonneg_right hb
    · rw [if_pos hB]
      exact le_add_of_nonneg_left ha
  have hs := mul_le_mul_of_nonneg_left (cubic_le x y hx hy) hw
  linarith only [hs, he']

variable {α ι : Type*}

private theorem restricted_sum (w : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Summable (fun i => if P i then w i else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro i
    split
    · exact hw i
    · exact le_rfl
  · intro i
    split
    · exact le_rfl
    · exact hw i

/-- Both summation procedures use the same local inequality. The exceptional
indices may contain disagreements of arbitrary size. -/
theorem compare {l : Filter α} [l.NeBot] {w : α → ι → ℝ} {x y : ι → ℝ}
    (H : DiagonalLaws l w x y) (hw : ∀ᶠ t in l, ∀ i, 0 ≤ w t i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (A B : ι → Prop) [DecidablePred A] [DecidablePred B]
    (cover : ∀ i, x i ≠ y i → A i ∨ B i)
    (tail : Tendsto (fun t => ∑' i, if B i then w t i else 0) l (𝓝 0)) :
    (2 : ℝ) / 9 ≤ liminf (fun t => ∑' i, if A i then w t i else 0) l := by
  obtain ⟨a, ha, ta⟩ := H.square
  obtain ⟨b, hb, tb⟩ := H.mixed
  obtain ⟨m, hm, tm⟩ := H.mass
  have hm' : ∀ᶠ t in l, HasSum (w t) (m t) := by
    filter_upwards [hm] with t ht
    simpa only [mul_one] using ht
  refine two_ninths_liminf ta tb tail ?_ (bounded_of_le_tendsto tm ?_)
  · filter_upwards [hw, ha, hb, hm'] with t ht hs hu hv
    have sa := restricted_sum (w t) A ht hv.summable
    have sb := restricted_sum (w t) B ht hv.summable
    exact hasSum_le (fun i => local_comparison (x i) (y i) (w t i)
      (hx i) (hy i) (ht i) (A i) (B i) (cover i))
      ((hs.mul_left 3).sub (hu.mul_left 2)) ((sa.hasSum.add sb.hasSum).mul_left 27)
  · filter_upwards [hw, hm'] with t ht hv
    refine hasSum_le ?_ (restricted_sum (w t) A ht hv.summable).hasSum hv
    intro i
    split
    · exact le_rfl
    · exact ht i

end GL2Mismatch
end
