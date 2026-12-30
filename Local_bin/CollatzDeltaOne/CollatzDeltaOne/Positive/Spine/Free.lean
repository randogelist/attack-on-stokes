import CollatzDeltaOne.Positive.Spine.Cap
import CollatzDeltaOne.Positive.Spine.Variation
import CollatzDeltaOne.Positive.Spine.Cuts

/-! Adding one free inverse step at a fixed cut.  For each suffix weight j
the residue bound contributes 3^(-j-1), cancelling the gain's factor 3^j. -/
noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The suffix weight cancels the residue scale. The extra bit and
the extra factor of three leave exactly one sixth. -/
private theorem free_scale (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    a / (b*2) * (c / (a*3)) ≤ c / b := by
  have he : a / (b*2) * (c / (a*3)) = c / b / 6 := by
    field_simp <;> ring
  rw [he]
  exact div_le_self (div_nonneg hc hb.le) (by norm_num)

private theorem free_layer (m d y j : ℕ) (hb : Fits m (d+1)) (hy : m*3^40 ≤ y)
    (hj : j ∈ range (d+1)) :
    (∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m *
      ((3:ℝ)^j / 2^(d+1) * (-gain d j (point y w)))) ≤
      cap m / 2^d * ∑ z ∈ range (3^(j+1)), |gain d j z| := by
  have hu : j+1 ≤ d+1 := mem_range.mp hj
  have hb' : Fits m (j+1) := ⟨hb.1, (Nat.mul_le_mul_left 45 hu).trans hb.2⟩
  have hs := cap_sum hb' hy (fun z => |gain d j z|) (fun _ => abs_nonneg _)
    (fun z => congrArg (fun x : ℝ => |x|) (gain_mod d j z))
  have he := free_scale ((3:ℝ)^j) ((2:ℝ)^d) (cap m)
    (by positivity) (by positivity) (by unfold cap; positivity)
  calc
    _ ≤ (3:ℝ)^j / 2^(d+1) *
        ∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m * |gain d j (point y w)| := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro w _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)) (by positivity)
    _ ≤ (3:ℝ)^j / 2^(d+1) *
        (cap m / 3^(j+1) * ∑ z ∈ range (3^(j+1)), |gain d j z|) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, pow_succ (2:ℝ) d, pow_succ (3:ℝ) j]
      exact mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => abs_nonneg _)

theorem free_step (m d y : ℕ) (hb : Fits m (d+1)) (hy : m*3^40 ≤ y) :
    cut m d y ≤ cut m (d+1) y + cap m * err d / 2^d := by
  rw [add_comm (cut m (d+1) y), ← sub_le_iff_le_add]
  calc
    _ = ∑ j ∈ range (d+1), ∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m *
        ((3:ℝ)^j / 2^(d+1) * (-gain d j (point y w))) := by
      rw [cut_eq m d y hy, cut_eq m (d+1) y hy, ← sum_sub_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro w _
      rw [← mul_sub, ← mul_sum, ← neg_sub, mass_step d (point y w)]
      simp only [mul_neg, sum_neg_distrib]
    _ ≤ ∑ j ∈ range (d+1), cap m / 2^d *
        ∑ z ∈ range (3^(j+1)), |gain d j z| :=
      sum_le_sum fun j hj => free_layer m d y j hb hy hj
    _ = cap m / 2^d * (∑ j ∈ range (d+1), ∑ z ∈ range (3^(j+1)), |gain d j z|) := by
      rw [mul_sum]
    _ ≤ cap m / 2^d * err d :=
      mul_le_mul_of_nonneg_left (gain_sum d) (by unfold cap; positivity)
    _ = _ := by rw [div_mul_eq_mul_div]

end CollatzDeltaOne.Positive
end
