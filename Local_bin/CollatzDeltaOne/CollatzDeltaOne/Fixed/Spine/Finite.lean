import CollatzDeltaOne.Spine.Witness

/-! A lower bound on the limit can be tested using finite ordinary
orbits at arbitrarily large cutoffs. The horizon may depend on the cutoff. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology
set_option autoImplicit false

def WitnessFloor (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop, ∃ T : ℕ,
    d - ε ≤ ((witnessed X T).card : ℝ) / (X : ℝ)

theorem witnessed_le (X T : ℕ) :
    ((witnessed X T).card : ℝ) / (X : ℝ) ≤ share X := by
  have hs : witnessed X T ⊆ Inverse.hits X := by
    intro n hn
    obtain ⟨hi, k, _, hk⟩ := (mem_witnessed X T n).mp hn
    obtain ⟨hp, hu⟩ := Finset.mem_Icc.mp hi
    exact (mem_hits X n).mpr ⟨hu, hp, k, hk⟩
  have hc := Finset.card_le_card hs
  rw [hits_count] at hc
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg X)

theorem floor_iff {δ d : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    WitnessFloor d ↔ d ≤ δ := by
  constructor
  · intro hf
    by_contra! h
    let ε := (d - δ) / 2
    have hp : 0 < ε := half_pos (sub_pos.mpr h)
    have hlt : δ < d - ε := by dsimp [ε]; linarith
    obtain ⟨X, ⟨T, hw⟩, hx⟩ :=
      ((hf ε hp).and_eventually (ht.eventually (gt_mem_nhds hlt))).exists
    exact (not_lt_of_ge (hw.trans (witnessed_le X T))) hx
  · intro hd ε he
    have hlt : d - ε < δ := (sub_lt_self d he).trans_le hd
    apply Filter.Eventually.frequently
    filter_upwards [ht.eventually (lt_mem_nhds hlt)] with X hx
    obtain ⟨T, hT⟩ := witnessed_eq X
    refine ⟨T, ?_⟩
    rw [hT, hits_count]
    exact le_of_lt hx

end CollatzDeltaOne.Fixed
