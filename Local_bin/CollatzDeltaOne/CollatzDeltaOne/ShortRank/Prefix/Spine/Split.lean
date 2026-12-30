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
  ⟨fun j => 2*j, fun i j h => by change 2*i = 2*j at h; omega⟩

private def oddStart : ℕ ↪ ℕ :=
  ⟨fun j => 2*j+1, fun i j h => by change 2*i+1 = 2*j+1 at h; omega⟩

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
    by_cases h : n % 2 = 0
    · have he : 2*(n/2) = n := by omega
      have hp : hit (n/2) := (hit_even (n/2)).mp (by rw [he]; exact hh)
      exact Or.inl ⟨n/2, (mem_hits X _).mpr ⟨by omega,hp⟩, he⟩
    · have he : 2*(n/2)+1 = n := by omega
      have hp : hit (3*(n/2)+2) := (hit_odd (n/2)).mp (by rw [he]; exact hh)
      exact Or.inr ⟨n/2, (mem_indices X _).mpr ⟨by omega,hp⟩, he⟩
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · obtain ⟨hle,hh⟩ := (mem_hits X j).mp hj
      change 2*j ≤ 2*X ∧ hit (2*j)
      exact ⟨by omega,(hit_even j).mpr hh⟩
    · obtain ⟨hlt,hh⟩ := (mem_indices X j).mp hj
      change 2*j+1 ≤ 2*X ∧ hit (2*j+1)
      exact ⟨by omega,(hit_odd j).mpr hh⟩

private theorem separate (X : ℕ) :
    Disjoint ((hits X).map evenStart) ((indices X).map oddStart) := by
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hn
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
  change 2*i = n at hi
  change 2*j+1 = n at hj
  omega

theorem count_split (X : ℕ) :
    DensityCounts.count hit (2*X+1) =
      DensityCounts.count hit (X+1) + (indices X).card := by
  rw [← hits_count (2*X), ← hits_count X, split_hits,
    Finset.card_union_of_disjoint (separate X), Finset.card_map, Finset.card_map]

theorem portion_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    Tendsto portion atTop (𝓝 δ) := by
  have hd : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with X hx
    change N ≤ 2*X
    omega
  have h := ((ht.comp hd).const_mul (2 : ℝ)).sub ht
  rw [show (2 : ℝ)*δ - δ = δ by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  change (2 : ℝ) * share (2*X) - share X = portion X
  unfold share portion
  rw [count_split, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp <;> ring

end
end CollatzDeltaOne.ShortRank.Prefix
