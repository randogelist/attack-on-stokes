import CollatzDeltaOne.Positive.Spine.Threshold
import CollatzDeltaOne.Positive.Trimmed.main
import CollatzDeltaOne.FixedNaturalDensity.main

/-!
One denominator works for all sufficiently large finite cutoffs and all
sufficiently deep inverse layers. The allowed orbit time can depend on X.
-/
namespace CollatzDeltaOne.Positive.Trimmed
open Filter Topology FixedNaturalDensity
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem fixed_positive : ∃! δ : ℝ, 0 < δ ∧ LimitAt δ := by
  obtain ⟨δ,hd,hu⟩ := unique_limit
  refine ⟨δ, ⟨(positive_iff_limit hd.2.2.1 hd.2.1).mp
    CollatzDeltaOne.Positive.Trimmed.main, hd⟩, ?_⟩
  exact fun z hz => hu z hz.2

theorem uniform_floor :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop,
      1 / ((d : ℚ)+1) < layerSum X ∧
      ∃ T : ℕ, X < (d+1) * (witnessed X T).card := by
  obtain ⟨δ,⟨hp,hd⟩,_⟩ := fixed_positive
  let a := min δ (δ * drift)
  have ha : 0 < a := lt_min hp (mul_pos hp drift_pos)
  obtain ⟨d,h⟩ := exists_nat_gt (1 / a)
  have hb : 1 / ((d : ℝ)+1) < a := by
    apply (div_lt_iff₀ (by positivity : 0 < (d : ℝ)+1)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp (h.trans (lt_add_of_pos_right _ zero_lt_one))
  have hs : Tendsto share atTop (𝓝 δ) := hd.2.2.1
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hs.eventually (lt_mem_nhds (hb.trans_le (min_le_left _ _))),
    hd.2.2.2.eventually (lt_mem_nhds (hb.trans_le (min_le_right _ _)))] with X hx hs' hm
  refine ⟨?_, (share_iff_witnessed d X hx).mp hs'⟩
  have he : (layerSum X : ℝ) = Inverse.mass X := by
    unfold layerSum Inverse.mass
    push_cast
    <;> rfl
  have hc : ((1 / ((d : ℚ) + 1) : ℚ) : ℝ) < (layerSum X : ℝ) ↔
      1 / ((d : ℚ) + 1) < layerSum X := Rat.cast_lt
  apply hc.mp
  rw [he]
  push_cast
  exact hm

theorem positive_lower : DensityCounts.PositiveLower (CollatzDensity.Predecessor 1) := by
  obtain ⟨d,h⟩ := uniform_floor
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨d+1, Nat.succ_pos _, N+1, ?_⟩
  intro X hx
  obtain ⟨Y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show X ≠ 0 by omega)
  obtain ⟨T,ht⟩ := (hN Y (by omega)).2
  exact Nat.succ_le_of_lt (ht.trans_le (Nat.mul_le_mul_left _ (witnessed_le_count Y T)))

#print axioms weight_at
#print axioms close_at
#print axioms explicit_of_early
#print axioms fixed_positive
#print axioms uniform_floor
#print axioms positive_lower

end CollatzDeltaOne.Positive.Trimmed
