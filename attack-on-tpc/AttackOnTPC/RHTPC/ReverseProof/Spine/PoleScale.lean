import AttackOnTPC.RHTPC.Spine.MellinRates

/-!
# A Mellin scale and two intermediate exponential rates

The estimate log (b/r) ≥ (b-r)/b allows an explicit integer cutoff.
The second lemma also works if a different pole gives a smaller radius.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

theorem exists_pole_scale {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) :
    ∃ t : ℕ, 0 < t ∧
      5/2 < (t:ℝ)^2 * Real.log (mellinScale t / (((t:ℝ)+2)^2 - β)) := by
  have hd : 0 < β - 1/2 := sub_pos.mpr hb
  obtain ⟨t, ht⟩ := exists_nat_gt (max 1 (25 / (β - 1/2)))
  have ht1 : 1 < (t:ℝ) := (le_max_left _ _).trans_lt ht
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans ht1
  have h25 : 25 < (t:ℝ) * (β - 1/2) :=
    (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt ht)
  let b := mellinScale t
  let r := ((t:ℝ)+2)^2 - β
  have hb' : 0 < b := by unfold b mellinScale; positivity
  have hr : 0 < r := by
    unfold r
    nlinarith only [sq_nonneg (t:ℝ), ht0, hu]
  have hlog : (b - r) / b ≤ Real.log (b / r) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr hb')
    rw [Real.log_div hr.ne' hb'.ne'] at h
    rw [Real.log_div hb'.ne' hr.ne', sub_div, div_self hb'.ne']
    linarith only [h]
  refine ⟨t, Nat.cast_pos.mp ht0, ?_⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlog (sq_nonneg (t:ℝ)))
  rw [← mul_div_assoc, lt_div_iff₀ hb']
  unfold b r mellinScale
  nlinarith only [ht1, mul_lt_mul_of_pos_right h25 ht0]

theorem exists_rate_gap {t : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hg : 5/2 < (t:ℝ)^2 * Real.log (mellinScale t / r)) :
    ∃ L G : ℝ, 1 ≤ L ∧ mellinScale t / R < L ∧ L < G ∧ G < mellinScale t / r ∧
      5/2 < (t:ℝ)^2 * Real.log L := by
  have hb : 0 < mellinScale t := by unfold mellinScale; positivity
  have ht : 0 < (t:ℝ)^2 := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) (sq_nonneg (t:ℝ))
    rw [hz, zero_mul] at hg
    norm_num at hg
  let q := (5/2) / (t:ℝ)^2
  have hq : q < Real.log (mellinScale t / r) := by
    apply (div_lt_iff₀ ht).mpr
    rw [mul_comm]
    exact hg
  have he : Real.exp q < mellinScale t / r := by
    simpa only [Real.exp_log (div_pos hb hr)] using Real.exp_lt_exp.mpr hq
  have hd : mellinScale t / R < mellinScale t / r :=
    div_lt_div_of_pos_left hb hr hR
  obtain ⟨L, hL, hL'⟩ := exists_between (max_lt hd he)
  obtain ⟨G, hLG, hG⟩ := exists_between hL'
  have heL : Real.exp q < L := (le_max_right _ _).trans_lt hL
  have h1 : 1 ≤ Real.exp q := by
    have hq0 : 0 ≤ q := by unfold q; positivity
    linarith only [hq0, Real.add_one_le_exp q]
  refine ⟨L, G, h1.trans heL.le, (le_max_left _ _).trans_lt hL, hLG, hG, ?_⟩
  have hl := Real.log_lt_log (Real.exp_pos q) heL
  rw [Real.log_exp] at hl
  rw [mul_comm]
  exact (div_lt_iff₀ ht).mp hl

end AttackOnTPC.RHTPC
