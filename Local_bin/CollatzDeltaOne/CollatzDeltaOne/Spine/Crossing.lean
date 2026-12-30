import CollatzDeltaOne.Spine.Statement
import CollatzDeltaOne.Spine.Telescope

/-! Exact signed crossing at every integral cutoff for the basin of 1. -/

namespace CollatzDeltaOne

open Inverse CollatzAP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def reciprocal (n : ℕ) : ℝ := ∑ x ∈ hits n, (x : ℝ)⁻¹

theorem hit_step (n : ℕ) : hit (H n) ↔ hit n := by
  have hm : Meets n (H n) := meets_orbit 1 n
  constructor
  · intro hn
    refine ⟨?_, (CollatzDensity.terminates_iff_ordinary n).mp ?_⟩
    · have hp : 0 < H n := hn.1
      unfold H at hp
      split at hp <;> omega
    · exact terminates_of_meets hm ((CollatzDensity.terminates_iff_ordinary _).mpr hn.2)
  · intro hn
    exact ⟨CollatzDensity.h_positive n hn.1, (CollatzDensity.terminates_iff_ordinary _).mp
      (terminates_of_meets (meets_symm hm) ((CollatzDensity.terminates_iff_ordinary _).mpr hn.2))⟩

theorem mem_hits (b n : ℕ) : n ∈ hits b ↔ n ≤ b ∧ hit n := by
  classical
  rw [hits, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩⟩

private def twice : ℕ ↪ ℕ :=
  ⟨fun x => 2 * x, fun x y h => by change 2*x = 2*y at h; omega⟩

private def fringe (b : ℕ) : Finset ℕ := hits b \ hits (b / 3)

private theorem mem_fringe (b n : ℕ) :
    n ∈ fringe b ↔ n ≤ b ∧ b / 3 < n ∧ hit n := by
  rw [fringe, Finset.mem_sdiff, mem_hits, mem_hits]
  constructor
  · rintro ⟨⟨hl,hh⟩,ht⟩
    exact ⟨hl, lt_of_not_ge (fun h => ht ⟨h,hh⟩), hh⟩
  · rintro ⟨hl,ht,hh⟩
    exact ⟨⟨hl,hh⟩,fun h => (not_le_of_gt ht) h.1⟩

private theorem crossing_partition (b : ℕ) :
    (hits b).biUnion children =
      hits (2 * b / 3) ∪ (fringe b).map twice := by
  ext n
  have hpre : n ∈ (hits b).biUnion children ↔ H n ≤ b ∧ hit n := by
    rw [← hit_step n, ← mem_hits, Finset.mem_biUnion]
    constructor
    · rintro ⟨y,hy,hn⟩
      rw [(mem_children_iff y n).mp hn]
      exact hy
    · intro hn
      exact ⟨H n, hn, (mem_children_iff _ _).mpr rfl⟩
  rw [hpre, Finset.mem_union, mem_hits, Finset.mem_map]
  constructor
  · rintro ⟨hle,hh⟩
    by_cases h : n ≤ 2 * b / 3
    · exact Or.inl ⟨h,hh⟩
    · have he : n % 2 = 0 := by
        unfold H at hle
        split at hle <;> omega
      have hh' := (hit_step n).mpr hh
      rw [H, if_pos he] at hle hh'
      exact Or.inr ⟨n/2, (mem_fringe _ _).mpr ⟨hle, by omega, hh'⟩,
        by change 2*(n/2) = n; omega⟩
  · rintro (⟨hle,hh⟩ | ⟨x,hx,rfl⟩)
    · refine ⟨?_, hh⟩
      unfold H
      split <;> omega
    · obtain ⟨hle,_,hh⟩ := (mem_fringe _ _).mp hx
      change H (2*x) ≤ b ∧ hit (2*x)
      rw [← hit_step (2*x), h_double]
      exact ⟨hle,hh⟩

private theorem crossing_disjoint (b : ℕ) :
    Disjoint (hits (2 * b / 3)) ((fringe b).map twice) := by
  apply Finset.disjoint_left.mpr
  intro n hn ht
  obtain ⟨x,hx,hxn⟩ := Finset.mem_map.mp ht
  have hu := ((mem_fringe _ _).mp hx).2.1
  have hl := ((mem_hits _ _).mp hn).1
  change 2*x = n at hxn
  omega

private theorem fringe_sum (b : ℕ) :
    (∑ n ∈ (fringe b).map twice, (n : ℝ)⁻¹) =
      (reciprocal b - reciprocal (b/3)) / 2 := by
  have hs : hits (b/3) ⊆ hits b := by
    intro n hn
    obtain ⟨hle,hh⟩ := (mem_hits _ _).mp hn
    exact (mem_hits _ _).mpr ⟨by omega,hh⟩
  have hd : (∑ n ∈ fringe b, (n : ℝ)⁻¹) = reciprocal b - reciprocal (b/3) := by
    unfold fringe reciprocal
    rw [eq_sub_iff_add_eq, Finset.sum_sdiff hs]
  rw [Finset.sum_map, ← hd, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  change (((2*n : ℕ) : ℝ))⁻¹ = (n : ℝ)⁻¹ * (2 : ℝ)⁻¹
  push_cast
  rw [mul_inv_rev]

/-- Every odd input in range lies below floor(2b/3). The excess even
    inputs are doubles from (floor(b/3), b]. No rounding error occurs. -/
theorem signed_crossing_all (b : ℕ) :
    signed b = reciprocal (2*b/3) - reciprocal (b/3)/2 - reciprocal b/2 := by
  have hdis : Set.PairwiseDisjoint (↑(hits b) : Set ℕ) children := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro n hx hy
    exact hxy (((mem_children_iff _ _).mp hx).symm.trans ((mem_children_iff _ _).mp hy))
  have hs : (∑ n ∈ (hits b).biUnion children, (n : ℝ)⁻¹) =
      reciprocal b + signed b := by
    rw [Finset.sum_biUnion hdis]
    simp only [children_reciprocal, Finset.sum_add_distrib, reciprocal, signed]
  rw [crossing_partition, Finset.sum_union (crossing_disjoint b), fringe_sum] at hs
  change reciprocal (2*b/3) + (reciprocal b - reciprocal (b/3))/2 =
    reciprocal b + signed b at hs
  linarith only [hs]

theorem signed_crossing (Y : ℕ) :
    signed (3*Y) = reciprocal (2*Y) - reciprocal Y/2 - reciprocal (3*Y)/2 := by
  rw [signed_crossing_all, show 2*(3*Y)/3 = 2*Y by omega, show 3*Y/3 = Y by omega]

end
end CollatzDeltaOne
