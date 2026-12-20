import QQRH_PartB.Spine.Interval

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter Topology

private theorem square_sound {a : Bounds} {x : ℝ} (ha : Encloses a x) :
    Encloses (square a) (x ^ 2) := by
  obtain ⟨hl, hu⟩ := ha
  dsimp only [Encloses, square]
  constructor
  · split
    · simpa only [Rat.cast_zero] using sq_nonneg x
    next h =>
      simp only [Rat.cast_min, Rat.cast_pow]
      by_cases h₁ : a.lo ≤ 0
      · have h₂ : a.hi < 0 := lt_of_not_ge (fun he => h ⟨h₁, he⟩)
        have h₃ : (a.hi : ℝ) < 0 := by exact_mod_cast h₂
        refine (min_le_right _ _).trans ?_
        simpa only [neg_sq] using
          pow_le_pow_left₀ (neg_nonneg.mpr h₃.le) (neg_le_neg hu) 2
      · have h₂ : 0 < (a.lo : ℝ) := by exact_mod_cast lt_of_not_ge h₁
        exact (min_le_left _ _).trans (pow_le_pow_left₀ h₂.le hl 2)
  · simp only [Rat.cast_max, Rat.cast_pow]
    rcases le_total 0 x with hx | hx
    · exact (pow_le_pow_left₀ hx hu 2).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      simpa only [neg_sq] using
        pow_le_pow_left₀ (neg_nonneg.mpr hx) (neg_le_neg hl) 2

private theorem square_ends {a : ℕ → Bounds} {x : ℝ} (ha : Ends a x) :
    Ends (fun l => square (a l)) (x ^ 2) := by
  have hm : Tendsto (fun l => min (((a l).lo : ℝ) ^ 2) (((a l).hi : ℝ) ^ 2))
      atTop (𝓝 (x ^ 2)) := by
    simpa only [inf_idem] using (ha.1.pow 2).min (ha.2.pow 2)
  constructor
  · rcases lt_trichotomy x 0 with hx | hx | hx
    · refine hm.congr' ?_
      filter_upwards [ha.2.eventually (gt_mem_nhds hx)] with l hl
      have h : (a l).hi < 0 := by exact_mod_cast (show ((a l).hi : ℝ) < 0 from hl)
      simp [square, not_le.mpr h]
    · subst x
      rw [zero_pow (by decide : 2 ≠ 0)] at hm ⊢
      have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      refine (hc.if' (p := fun l => (a l).lo ≤ 0 ∧ 0 ≤ (a l).hi) hm).congr' ?_
      exact Eventually.of_forall fun l => by
        by_cases h : (a l).lo ≤ 0 ∧ 0 ≤ (a l).hi
        · simp only [square, if_pos h, Rat.cast_zero]
        · simp only [square, if_neg h, Rat.cast_min, Rat.cast_pow]
    · refine hm.congr' ?_
      filter_upwards [ha.1.eventually (lt_mem_nhds hx)] with l hl
      have h : 0 < (a l).lo := by exact_mod_cast (show 0 < ((a l).lo : ℝ) from hl)
      simp [square, not_le.mpr h]
  · simpa only [square, Rat.cast_max, Rat.cast_pow, sup_idem] using
      (ha.1.pow 2).max (ha.2.pow 2)

theorem Tracks.square {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) :
    Tracks (fun l => (f l).bind (fun a => some (Enclosure.square a))) (x ^ 2) := by
  refine hf.lift (fun _ a => some (Enclosure.square a)) ?_ ?_
  · intro l _ a b ha hb
    cases hb
    exact square_sound ha
  · intro u hu
    exact ⟨fun l => Enclosure.square (u l), Eventually.of_forall fun _ => rfl,
      square_ends hu⟩

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
