import CollatzDeltaOne.GoodPaths.PrefixCriterion

/-!
Sharp comparison with a prescribed real lower bound. For each ratio a/b
strictly below the threshold, the test asks for a prefix of size at
least b. The witness horizon may vary. There is no comparison at the
threshold itself.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

def PrefixFloor (r : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∀ a : ℕ, (a:ℝ) / b < r →
    ∃ X : ℕ, b ≤ X ∧ RatioTest a b X

private theorem between {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (N : ℕ) :
    ∃ a b : ℕ, N < b ∧ u < (a:ℝ) / b ∧ (a:ℝ) / b < v := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (N:ℝ) (1 / (v-u)))
  have hbN : N < b := Nat.cast_lt.mp ((le_max_left _ _).trans_lt hb)
  have hb0 : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega : 0 < b)
  have hgap : 1 < (b:ℝ) * (v-u) :=
    (div_lt_iff₀ (sub_pos.mpr huv)).mp ((le_max_right _ _).trans_lt hb)
  refine ⟨⌊u * (b:ℝ)⌋₊+1, b, hbN, ?_, ?_⟩
  · rw [lt_div_iff₀ hb0, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ hb0, Nat.cast_add, Nat.cast_one]
    rw [mul_sub, mul_comm (b:ℝ) v, mul_comm (b:ℝ) u] at hgap
    linarith only [hgap, Nat.floor_le (mul_nonneg hu hb0.le)]

theorem floor_iff_of_limit {δ r : ℝ} (hδ : 0 ≤ δ)
    (ht : Tendsto share atTop (𝓝 δ)) :
    r ≤ δ ↔ PrefixFloor r := by
  constructor
  · intro hr b hb a ha
    obtain ⟨X,hX,hshare⟩ := ((eventually_ge_atTop b).and
      (ht.eventually (lt_mem_nhds (ha.trans_le hr)))).exists
    have hh : (a:ℝ) / b < share X := hshare
    exact ⟨X,hX,(ratio_iff_share a hb (hb.trans_le hX)).mpr hh.le⟩
  · intro h
    by_contra! hlt
    let u := δ + (r-δ)/2
    have h₁ : δ < u := by unfold u; linarith only [hlt]
    have h₂ : u < r := by unfold u; linarith only [hlt]
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h₁))
    obtain ⟨a,b,hb,hl,hr⟩ := between (hδ.trans h₁.le) h₂ N
    have hb0 : 0 < b := by omega
    obtain ⟨X,hX,hX'⟩ := h b hb0 a hr
    have hu : share X < u := hN X (hb.le.trans hX)
    have hw := (ratio_iff_share a hb0 (hb0.trans_le hX)).mp hX'
    exact (not_lt_of_ge hw) (hu.trans hl)

/-- The r7 constant is left symbolic. The required finite comparisons
remain a separate obligation. -/
theorem explicit_iff_prefix_floor :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ PrefixFloor lower := by
  obtain ⟨δ,hδ,hu,hlim⟩ := CollatzDeltaOne.prefix_limit
  have ht : Tendsto share atTop (𝓝 δ) := hlim
  constructor
  · rintro ⟨_,d,hd,_,hdlim⟩
    have he : d = δ := tendsto_nhds_unique hdlim ht
    exact (floor_iff_of_limit hδ ht).mp (hd.trans_eq he)
  · intro h
    exact ⟨lower_pos, δ, (floor_iff_of_limit hδ ht).mpr h, hu, ht⟩

#print axioms CollatzDeltaOne.GoodPaths.explicit_iff_prefix_floor

end
end CollatzDeltaOne.GoodPaths
