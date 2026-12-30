import CollatzDeltaOne.Spine.Witness
import CollatzDeltaOne.FixedNaturalDensity.Spine.Criterion

/-!
A fixed positive fraction can be witnessed by finite ordinary orbits
at arbitrarily large inclusive cutoffs. The denominator is chosen once.
The time bound may depend on the cutoff.
-/

namespace CollatzDeltaOne.FixedNaturalDensity
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem witnessed_le_count (X T : ℕ) :
    (witnessed X T).card ≤ DensityCounts.count hit (X+1) := by
  rw [← hits_count]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hm,k,_,hk⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hm
  exact (mem_hits X n).mpr ⟨hu,hp,k,hk⟩

private theorem share_iff_count (d X : ℕ) (hx : 0 < X) :
    1 / ((d : ℝ)+1) < share X ↔
      X < (d+1) * DensityCounts.count hit (X+1) := by
  have hd : 0 < (d : ℝ)+1 := by positivity
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  rw [share, div_lt_div_iff₀ hd hx', one_mul, mul_comm _ ((d : ℝ)+1)]
  constructor <;> intro h <;> exact_mod_cast h

/-- At one positive cutoff, some finite time witnesses exactly the
same strict share test as the unbounded orbit predicate. -/
theorem share_iff_witnessed (d X : ℕ) (hx : 0 < X) :
    1 / ((d : ℝ)+1) < share X ↔
      ∃ T : ℕ, X < (d+1) * (witnessed X T).card := by
  rw [share_iff_count d X hx]
  constructor
  · intro h
    obtain ⟨T,hT⟩ := witnessed_eq X
    exact ⟨T, by rw [hT,hits_count]; exact h⟩
  · rintro ⟨T,hT⟩
    exact hT.trans_le (Nat.mul_le_mul_left (d+1) (witnessed_le_count X T))

/-- The density limit converts frequent finite witnesses into positive
natural density. This equivalence asserts no particular value of d. -/
theorem positive_iff_witnessed :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ d : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∃ T : ℕ, X < (d+1) * (witnessed X T).card := by
  obtain ⟨A,_,_,hu,ht⟩ := density_limit
  rw [positive_iff_limit ht hu, positive_iff_frequent ht]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    intro N
    obtain ⟨X,hX,h⟩ := hd (N+1)
    exact ⟨X,by omega,(share_iff_witnessed d X (by omega)).mp h⟩
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    intro N
    obtain ⟨X,hX,h⟩ := hd (N+1)
    exact ⟨X,by omega,(share_iff_witnessed d X (by omega)).mpr h⟩

/-- Each comparison uses finite orbits. Only the denominator must be
uniform in the cutoff. The time bound can vary with the cutoff. -/
theorem layer_iff_witnessed :
    LayerFloor ↔
      ∃ d : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∃ T : ℕ, X < (d+1) * (witnessed X T).card :=
  positive_iff_layer.symm.trans positive_iff_witnessed

theorem positive_of_weight_nonvanishing
    (hw : ¬ Tendsto Inverse.weight atTop (𝓝 0)) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨δ,hd,_⟩ := unique_limit
  apply (positive_iff_limit hd.2.2.1 hd.2.1).mpr
  by_contra! h
  have he : δ = 0 := le_antisymm h hd.1
  have hm := hd.2.2.2.const_mul (4 : ℝ)
  rw [he, zero_mul, mul_zero] at hm
  have hw0 (t : ℕ) : 0 ≤ Inverse.weight t := by
    unfold Inverse.weight
    exact Finset.sum_nonneg fun _ _ => by positivity
  exact hw (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hm hw0 Inverse.weight_le)

end CollatzDeltaOne.FixedNaturalDensity
