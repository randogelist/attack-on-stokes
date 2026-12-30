import CollatzDeltaOne.Single.Prefix.Spine.Count

/-! A uniform integer denominator works for every inclusive prefix.
The time at which enough starts have been witnessed can depend on X. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

def UniformPrefix : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, ∃ T : ℕ, X ≤ M * (witnessed X T).card

theorem uniform_of_positive (h : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY) :
    UniformPrefix := by
  obtain ⟨δ,hd,_,ht⟩ := h
  choose τ hτ using witnessed_eq
  have hs : ∀ᶠ X : ℕ in atTop, (δ/2) * (X:ℝ) ≤ ((witnessed X (τ X)).card:ℝ) := by
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hd)),
      eventually_gt_atTop (0:ℕ)] with X hx hx'
    rw [hτ X,hits_count]
    change δ/2 < (DensityCounts.count hit (X+1):ℝ) / (X:ℝ) at hx
    have hX : (0:ℝ) < X := Nat.cast_pos.mpr hx'
    exact ((lt_div_iff₀ hX).mp hx).le
  obtain ⟨M,hm,hM⟩ := counts_of_slope τ (half_pos hd) hs
  exact ⟨M,hm,fun X => ⟨τ X,hM X⟩⟩

/-- Keep the very same denominator when passing from finite witnesses
to a lower bound for any ordinary prefix limit. -/
theorem lower_of_witnesses {M : ℕ} (hm : 0 < M)
    (h : ∀ X : ℕ, ∃ T : ℕ, X ≤ M * (witnessed X T).card)
    {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) : 1 / (M:ℝ) ≤ δ := by
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  obtain ⟨T,hT⟩ := h X
  have hc : (witnessed X T).card ≤ DensityCounts.count hit (X+1) := by
    rw [← hits_count]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hi,k,_,hk⟩ := (mem_witnessed X T n).mp hn
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hi
    exact (mem_hits X n).mpr ⟨hu,hp,k,hk⟩
  have hi := hT.trans (Nat.mul_le_mul_left M hc)
  change 1 / (M:ℝ) ≤ (DensityCounts.count hit (X+1) : ℝ) / (X:ℝ)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < M)
    (Nat.cast_pos.mpr hx : (0:ℝ) < X), one_mul, mul_comm _ (M:ℝ)]
  exact_mod_cast hi

end CollatzDeltaOne.Single.Prefix
