import CollatzDeltaOne.Positive.Prefix.Spine.Dyadic

/-!
Arbitrarily large successful dyadic cutoffs force a lower bound for the
existing density limit. This argument does not interpolate between
successive cutoffs. The same denominator is retained in the limit.
-/
namespace CollatzDeltaOne.Positive.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Only integer arithmetic and bounded ordinary orbits occur in this test. -/
def ratioAt (p q j T : ℕ) : Bool :=
  decide (p * 2^j ≤ q * (witnessed (2^j) T).card)

theorem ratioAt_iff (p q j T : ℕ) :
    ratioAt p q j T = true ↔ p * 2^j ≤ q * (witnessed (2^j) T).card := by
  unfold ratioAt
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem share_iff_ratio (p q j : ℕ) (hq : 0 < q) :
    (p : ℝ) / q ≤ share (2^j) ↔ ∃ T : ℕ, ratioAt p q j T = true := by
  have he : (p : ℝ) / q ≤ share (2^j) ↔
      p * 2^j ≤ q * DensityCounts.count hit (2^j + 1) :=
    ratio_iff_mul p q (DensityCounts.count hit (2^j+1)) (2^j) hq (Nat.pow_pos (by decide))
  rw [he]
  constructor
  · intro h
    obtain ⟨T,ht⟩ := witnessed_eq (2^j)
    refine ⟨T, (ratioAt_iff p q j T).mpr ?_⟩
    rw [ht, hits_count]
    exact h
  · rintro ⟨T,ht⟩
    have hc := Finset.card_le_card (witnessed_subset (2^j) T)
    rw [hits_count] at hc
    exact ((ratioAt_iff p q j T).mp ht).trans (Nat.mul_le_mul_left q hc)

def CofinalRatio (p q : ℕ) : Prop :=
  ∀ J : ℕ, ∃ j ≥ J, ∃ T : ℕ, ratioAt p q j T = true

private theorem index_le_pow (j : ℕ) : j ≤ 2^j :=
  Nat.le_of_lt Nat.lt_two_pow_self

theorem ratio_le_of_cofinal {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    {p q : ℕ} (hq : 0 < q) (h : CofinalRatio p q) : (p : ℝ) / q ≤ δ := by
  by_contra! hlt
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hlt))
  obtain ⟨j,hj,hj'⟩ := h B
  have hs : share (2^j) < (p : ℝ) / q := hB _ (hj.trans (index_le_pow j))
  exact (not_le_of_gt hs) ((share_iff_ratio p q j hq).mpr hj')

theorem cofinal_of_ratio_lt {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    {p q : ℕ} (hq : 0 < q) (hl : (p : ℝ) / q < δ) : CofinalRatio p q := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hl))
  intro J
  let j := max B J
  have hj : B ≤ j := le_max_left _ _
  have hs : (p : ℝ) / q < share (2^j) := hB _ (hj.trans (index_le_pow j))
  exact ⟨j,le_max_right _ _,(share_iff_ratio p q j hq).mp hs.le⟩

theorem reciprocal_of_cofinal {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    {K : ℕ} (hK : 0 < K)
    (h : ∀ J : ℕ, ∃ j ≥ J, ∃ T : ℕ, checkAt K j T = true) :
    1 / (K : ℝ) ≤ δ := by
  have hc : CofinalRatio 1 K := by
    intro J
    obtain ⟨j,hj,T,hT⟩ := h J
    refine ⟨j,hj,T,(ratioAt_iff 1 K j T).mpr ?_⟩
    rw [one_mul]
    exact (checkAt_iff K j T).mp hT
  simpa only [Nat.cast_one] using ratio_le_of_cofinal ht hK hc

theorem positive_iff_cofinal :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ K : ℕ, 0 < K ∧ ∀ J : ℕ, ∃ j ≥ J, ∃ T : ℕ, checkAt K j T = true := by
  constructor
  · intro hp
    obtain ⟨K,hK,h⟩ := positive_iff_dyadic.mp hp
    exact ⟨K,hK,fun J => ⟨J,le_rfl,h J⟩⟩
  · rintro ⟨K,hK,h⟩
    obtain ⟨δ,_,hu,ht⟩ := prefix_limit
    have ht' : Tendsto share atTop (𝓝 δ) := ht
    have hb := reciprocal_of_cofinal ht' hK h
    have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    exact ⟨δ,(one_div_pos.mpr hk).trans_le hb,hu,ht⟩

#print axioms CollatzDeltaOne.Positive.Prefix.positive_iff_cofinal

end CollatzDeltaOne.Positive.Prefix
