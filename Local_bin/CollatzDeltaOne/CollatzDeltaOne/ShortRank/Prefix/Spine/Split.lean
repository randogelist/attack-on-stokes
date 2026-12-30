import CollatzDeltaOne.Prefix

/-!
C(X) counts starts through X that reach 1. In the first 2X starts,
the even starts contribute C(X). The remaining X odd starts map
bijectively to the first X members of the progression 3j+2.
-/
namespace CollatzDeltaOne.ShortRank.Prefix
open CollatzDeltaOne.Inverse
open Filter Topology
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

def indices (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun j => hit (3*j+2)

def portion (X : ℕ) : ℝ := ((indices X).card : ℝ) / (X : ℝ)

private def evenStart : ℕ ↪ ℕ :=
  ⟨fun j => 2*j, fun _ _ h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h⟩

private def oddStart : ℕ ↪ ℕ :=
  ⟨fun j => 2*j+1, fun _ _ h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.succ.inj h)⟩

private theorem hit_even (n : ℕ) : hit (2*n) ↔ hit n := by
  simpa only [CollatzAP.h_double] using (hit_step (2*n)).symm

private theorem hit_odd (n : ℕ) : hit (2*n+1) ↔ hit (3*n+2) := by
  simpa only [CollatzAP.h_double_add_one] using (hit_step (2*n+1)).symm

theorem mem_indices (X j : ℕ) : j ∈ indices X ↔ j < X ∧ hit (3*j+2) := by
  rw [indices, Finset.mem_filter, Finset.mem_range]

private theorem split_hits (X : ℕ) :
    hits (2*X) = (hits X).map evenStart ∪ (indices X).map oddStart := by
  ext n
  rw [mem_hits, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨hn,hh⟩
    rcases Nat.even_or_odd' n with ⟨j,rfl | rfl⟩
    · have hle := Nat.le_of_mul_le_mul_left hn Nat.zero_lt_two
      exact Or.inl ⟨j,(mem_hits X j).mpr ⟨hle,(hit_even j).mp hh⟩,rfl⟩
    · have hlt : 2*j < 2*X := hn
      have hj : j < X := lt_of_not_ge fun h => hlt.not_ge (Nat.mul_le_mul_left 2 h)
      exact Or.inr ⟨j,(mem_indices X j).mpr ⟨hj,(hit_odd j).mp hh⟩,rfl⟩
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · obtain ⟨hle,hh⟩ := (mem_hits X j).mp hj
      change 2*j ≤ 2*X ∧ hit (2*j)
      exact ⟨Nat.mul_le_mul_left 2 hle,(hit_even j).mpr hh⟩
    · obtain ⟨hlt,hh⟩ := (mem_indices X j).mp hj
      change 2*j+1 ≤ 2*X ∧ hit (2*j+1)
      exact ⟨Nat.mul_lt_mul_of_pos_left hlt Nat.zero_lt_two,(hit_odd j).mpr hh⟩

private theorem separate (X : ℕ) :
    Disjoint ((hits X).map evenStart) ((indices X).map oddStart) := by
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hn
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
  change 2*i = n at hi
  change 2*j+1 = n at hj
  exact Nat.not_even_two_mul_add_one j ⟨i,hj.trans (hi.symm.trans (two_mul i))⟩

theorem count_split (X : ℕ) :
    DensityCounts.count hit (2*X+1) =
      DensityCounts.count hit (X+1) + (indices X).card := by
  rw [← hits_count (2*X), ← hits_count X, split_hits,
    Finset.card_union_of_disjoint (separate X), Finset.card_map, Finset.card_map]

/-- Cancel only the factor two. No positivity hypothesis on X is needed. -/
theorem portion_eq (X : ℕ) : 2 * share (2*X) - share X = portion X := by
  unfold share portion
  rw [count_split, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    add_div, add_sub_cancel_left]

theorem portion_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    Tendsto portion atTop (𝓝 δ) := by
  have hd : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with X hx
    exact hx.trans (Nat.le_mul_of_pos_left X Nat.zero_lt_two)
  have h := ((ht.comp hd).const_mul (2 : ℝ)).sub ht
  rw [two_mul δ, add_sub_cancel_right] at h
  exact h.congr' (Eventually.of_forall portion_eq)

end
end CollatzDeltaOne.ShortRank.Prefix
