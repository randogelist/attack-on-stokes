import CollatzDeltaOne.ShortRank.Prefix.Spine.Finite

/-!
The ordinary prefix and the progression 3j+2 have the same limit.
The two tests characterize bounds on this number. Neither test is
assumed in the proof of the common limit.
-/
namespace CollatzDeltaOne.ShortRank.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem main :
    ∃! δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      Tendsto portion atTop (𝓝 δ) ∧
      Tendsto (fun n : ℕ => portion (2^n)) atTop (𝓝 δ) := by
  obtain ⟨δ,hn,hu,ht⟩ := CollatzDeltaOne.prefix_limit
  have hs : Tendsto share atTop (𝓝 δ) := ht
  refine ⟨δ,⟨hn,hu,hs,portion_limit hs,dyadic_limit hs⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2.1 hs

/-- An arbitrarily small loss is necessary to allow equality at d. -/
def FloorTest (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∃ T : ℕ,
    d - ε ≤ ((captured (2^n) T).card : ℝ) / ((2^n : ℕ) : ℝ)

theorem floor_iff {d δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    FloorTest d ↔ d ≤ δ := by
  have hp := dyadic_limit ht
  constructor
  · intro test
    by_contra! h
    let ε := (d - δ) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr h)
    have hlt : δ < d - ε := by dsimp [ε]; linarith
    obtain ⟨n,⟨T,hw⟩,hn⟩ :=
      ((test ε he).and_eventually (hp.eventually (gt_mem_nhds hlt))).exists
    have hc : ((captured (2^n) T).card : ℝ) / ((2^n : ℕ) : ℝ) ≤ portion (2^n) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (captured_le (2^n) T))
        (Nat.cast_nonneg (2^n : ℕ))
    exact (not_lt_of_ge (hw.trans hc)) hn
  · intro hd ε he
    have hlt := (sub_lt_self d he).trans_le hd
    apply Filter.Eventually.frequently
    filter_upwards [hp.eventually (lt_mem_nhds hlt)] with n hn
    obtain ⟨T,hT⟩ := captured_eq (2^n)
    refine ⟨T,?_⟩
    rw [hT]
    exact le_of_lt hn

theorem explicit_iff :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ FloorTest lower := by
  constructor
  · rintro ⟨_,δ,hl,_,ht⟩
    exact (floor_iff ht).mpr hl
  · intro h
    obtain ⟨A,_,_,hu,ht⟩ := density_limit
    exact ⟨lower_pos,A / drift,(floor_iff ht).mp h,hu,ht⟩

#print axioms count_split
#print axioms main
#print axioms positive_iff
#print axioms explicit_iff

end CollatzDeltaOne.ShortRank.Prefix
