import OZDI_asym.FixedOdd

/-! A geometric tail estimate that distinguishes the first nonconstant weight. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- Above the first nonconstant weight, use the additive gap between the
height and the ratio minus one. At that first weight, the tail has all
weights at most one, so its ceiling can be lowered independently of X. -/
theorem sharp_dominant_sum {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    (r H X : ℝ) (hr : 1 < r) (hH : 0 ≤ H) (hsmall : H ≤ X / 2)
    (hgap : H + 7 / 16 ≤ r - 1)
    (hw : ∀ i ∈ S, 0 < w i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i * r ≤ w j ∨ w j * r ≤ w i)
    (hf : ∀ i ∈ S, w i ≤ ‖f i‖ ∧ ‖f i‖ ≤ H * w i)
    (hdich : ∀ i ∈ S, w i ≤ 1 ∨ w i = X ∨ X * r ≤ w i)
    (i : ι) (hi : i ∈ S) (hx : X ≤ w i) (hx1 : 1 < X) (hr10 : 10 ≤ r) :
    (7 / 16 : ℝ) * X ≤ ‖∑ j ∈ S, f j‖ := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hX0 : 0 < X := zero_lt_one.trans hx1
  have hpos : 0 < r - 1 := sub_pos.mpr hr
  have below (T : Finset ι) (hT : T ⊆ S) (k : ι) (hk : k ∈ T)
      (hm : ∀ j ∈ T, w j ≤ w k) : ∀ j ∈ T.erase k, w j * r ≤ w k := by
    intro j hj
    obtain ⟨hne, hjT⟩ := Finset.mem_erase.mp hj
    rcases hsep j (hT hjT) k (hT hk) hne with h | h
    · exact h
    · have hlt : w k < w k * r := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hr (hw k (hT hk))
      exact False.elim ((not_le_of_gt hlt) (h.trans (hm j hjT)))
  have tail (T : Finset ι) : T ⊆ S → ∀ M : ℝ, 0 ≤ M →
      (∀ j ∈ T, w j * r ≤ M) → (r - 1) * ‖∑ j ∈ T, f j‖ ≤ H * M := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT M hM hB
      by_cases he : T = ∅
      · rw [he, Finset.sum_empty, norm_zero, mul_zero]
        exact mul_nonneg hH hM
      obtain ⟨k, hk, hm⟩ := T.exists_max_image w (Finset.nonempty_iff_ne_empty.mpr he)
      have hkS := hT hk
      have hsub : T.erase k ⊆ S := (Finset.erase_subset k T).trans hT
      have hrest := ih (T.erase k) (Finset.erase_ssubset hk) hsub (w k)
        (hw k hkS).le (below T hT k hk hm)
      rw [← Finset.add_sum_erase T f hk]
      calc
        (r - 1) * ‖f k + ∑ j ∈ T.erase k, f j‖
            ≤ (r - 1) * (‖f k‖ + ‖∑ j ∈ T.erase k, f j‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos.le
        _ ≤ (r - 1) * (H * w k) + H * w k := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left (hf k hkS).2 hpos.le) hrest
        _ = H * (w k * r) := by ring
        _ ≤ H * M := mul_le_mul_of_nonneg_left (hB k hk) hH
  obtain ⟨k, hk, hm⟩ := S.exists_max_image w ⟨i, hi⟩
  have hsub : S.erase k ⊆ S := Finset.erase_subset k S
  have hb := below S (fun _ hj => hj) k hk hm
  have hlower : w k ≤ ‖∑ j ∈ S, f j‖ + ‖∑ j ∈ S.erase k, f j‖ := by
    refine (hf k hk).1.trans ?_
    rw [← Finset.add_sum_erase S f hk]
    simpa only [add_sub_cancel_right] using
      norm_sub_le (f k + ∑ j ∈ S.erase k, f j) (∑ j ∈ S.erase k, f j)
  suffices ht : (r - 1) * ‖∑ j ∈ S.erase k, f j‖ ≤
      (r - 1) * (w k - 7 / 16 * X) by
    by_contra! h
    have hc : w k - 7 / 16 * X < ‖∑ j ∈ S.erase k, f j‖ := by
      linarith only [hlower, h]
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hc hpos)) ht
  rcases hdich k hk with hunit | heq | hbig
  · exact False.elim ((not_le_of_gt hx1) ((hx.trans (hm i hi)).trans hunit))
  · have hXr : X < X * r := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hr hX0
    have hbound : ∀ j ∈ S.erase k, w j * r ≤ r := by
      intro j hj
      have hlt : w j < w j * r := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hr (hw j (hsub hj))
      have hjX : w j < X := hlt.trans_le ((hb j hj).trans heq.le)
      rcases hdich j (hsub hj) with h | h | h
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right h hr0.le
      · exact False.elim (hjX.ne h)
      · exact False.elim ((not_le_of_gt hjX) (hXr.le.trans h))
    refine (tail (S.erase k) hsub r hr0.le hbound).trans ?_
    rw [heq]
    calc
      H * r ≤ X / 2 * r := mul_le_mul_of_nonneg_right hsmall hr0.le
      _ = (r - 1) * (X - 7 / 16 * X) - X * (r - 9) / 16 := by ring
      _ ≤ (r - 1) * (X - 7 / 16 * X) :=
        sub_le_self _ (div_nonneg (mul_nonneg hX0.le (by linarith only [hr10])) (by norm_num))
  · have hXk : (r - 1) * X ≤ w k := by
      refine le_trans ?_ hbig
      rw [mul_comm X r]
      exact mul_le_mul_of_nonneg_right (sub_le_self r zero_le_one) hX0.le
    refine (tail (S.erase k) hsub (w k) (hw k hk).le hb).trans ?_
    calc
      H * w k ≤ (r - 1 - 7 / 16) * w k :=
        mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hgap) (hw k hk).le
      _ = (r - 1) * w k - 7 / 16 * w k := sub_mul _ _ _
      _ ≤ (r - 1) * w k - 7 / 16 * ((r - 1) * X) :=
        sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hXk (by norm_num : (0 : ℝ) ≤ 7 / 16))
      _ = (r - 1) * (w k - 7 / 16 * X) := by ring

end Secondgen.Admission.FixedOdd

end
