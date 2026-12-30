import CollatzDeltaOne.ShortCut.Prefix.Spine.Cost
import CollatzDeltaOne.ShortCut.Prefix.Spine.Harmonic

/-! Compare the sum of the first 16r inverse masses to success counts
on dyadic prefixes. The time bound 32r is shared across the block. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable def fraction (c : Counter) (T j : ℕ) : ℝ :=
  (c (2^j) T : ℝ) / (2:ℝ)^j

noncomputable def blockSum (c : Counter) (r : ℕ) : ℝ :=
  ∑ i ∈ range (15*r+1), fraction c (32*r) (r+i)

theorem all_mono_time (X : ℕ) {T U : ℕ} (ht : T ≤ U) :
    allStarts X T ≤ allStarts X U := by
  unfold allStarts
  apply card_le_card
  intro n hn
  obtain ⟨hx,k,hk,he⟩ := (mem_witnessed X T n).mp hn
  exact (mem_witnessed X U n).mpr ⟨hx,k,range_mono (Nat.succ_le_succ ht) hk,he⟩

theorem odd_mono_time (X : ℕ) {T U : ℕ} (ht : T ≤ U) :
    oddStarts X T ≤ oddStarts X U := by
  unfold oddStarts
  apply card_le_card
  intro n hn
  obtain ⟨hw,ho⟩ := mem_filter.mp hn
  obtain ⟨hx,k,hk,he⟩ := (mem_witnessed (2*X) T n).mp hw
  exact mem_filter.mpr ⟨(mem_witnessed (2*X) U n).mpr
    ⟨hx,k,range_mono (Nat.succ_le_succ ht) hk,he⟩,ho⟩

private theorem all_fraction_le_one (T j : ℕ) :
    fraction allStarts T j ≤ 1 := by
  have hc : allStarts (2^j) T ≤ 2^j :=
    (card_le_card (bounded_subset (2^j) T)).trans (hits_bound _)
  unfold fraction
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr
  rw [one_mul]
  exact_mod_cast hc

/-- Bounded even starts at time T+1 have only T steps after halving. -/
private theorem parity_ineq (T j : ℕ) :
    2 * fraction allStarts (T+1) (j+1) ≤
      fraction oddStarts (T+1) j + fraction allStarts (T+1) j := by
  have h : allStarts (2^(j+1)) (T+1) ≤
      oddStarts (2^j) (T+1) + allStarts (2^j) (T+1) := by
    rw [pow_succ' (2:ℕ) j, ← finite_parity]
    exact add_le_add le_rfl (all_mono_time _ (Nat.le_succ T))
  have hr : (allStarts (2^(j+1)) (T+1) : ℝ) ≤
      (oddStarts (2^j) (T+1) : ℝ) + (allStarts (2^j) (T+1) : ℝ) := by
    exact_mod_cast h
  unfold fraction
  rw [← add_div, pow_succ (2:ℝ)]
  calc
    _ = (allStarts (2^(j+1)) (T+1) : ℝ) / (2:ℝ)^j := by
      field_simp
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hr (by positivity)

/-- The parity shift loses at most two normalized boundary terms. -/
theorem parity_sum (T r N : ℕ) :
    (∑ i ∈ range N, fraction allStarts (T+1) (r+i)) ≤
      (∑ i ∈ range N, fraction oddStarts (T+1) (r+i)) + 2 := by
  let f := fraction allStarts (T+1)
  let g := fraction oddStarts (T+1)
  have aux : ∀ k : ℕ, (∑ i ∈ range k, f (r+i)) + 2 * f (r+k) ≤
      (∑ i ∈ range k, g (r+i)) + 2 * f r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, show r+k.succ = r+k+1 by omega]
      have hp : 2 * f (r+k+1) ≤ g (r+k) + f (r+k) := parity_ineq T (r+k)
      linarith only [ih,hp]
  have hl : 0 ≤ f (r+N) := by unfold f fraction; positivity
  have hu : f r ≤ 1 := all_fraction_le_one _ _
  change (∑ i ∈ range N, f (r+i)) ≤ (∑ i ∈ range N, g (r+i)) + 2
  linarith only [aux N,hl,hu]

theorem tree_mass_sum (D : ℕ) :
    (∑ n ∈ Inverse.treePrefix D, (n:ℝ)⁻¹) =
      ∑ t ∈ range D, Inverse.mass t := by
  induction D with
  | zero => simp [Inverse.treePrefix]
  | succ D ih =>
    have hd : Disjoint (Inverse.layer D) (Inverse.treePrefix D) := by
      apply disjoint_left.mpr
      intro n hn hp
      obtain ⟨j,hj,h⟩ := (Inverse.mem_prefix_iff D n).mp hp
      exact disjoint_left.mp (Inverse.layer_disjoint hj) h hn
    rw [Inverse.treePrefix, sum_union hd, ih, sum_range_succ, add_comm] <;> rfl

private theorem ratio_share (D j : ℕ) :
    ratio (Inverse.treePrefix D) j ≤ share (2^j) := by
  have hs : under (Inverse.treePrefix D) j ⊆ Inverse.hits (2^j) := by
    intro n hn
    obtain ⟨ht,hx⟩ := mem_filter.mp hn
    exact (mem_hits _ _).mpr ⟨hx,tree_hit ht⟩
  rw [share_as_card, Nat.cast_pow, Nat.cast_ofNat]
  unfold ratio
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

private theorem ratio_time (D T j : ℕ) (ht : 2*D ≤ T) :
    ratio (Inverse.treePrefix D) j ≤ fraction allStarts T j := by
  have hs : under (Inverse.treePrefix D) j ⊆ witnessed (2^j) T := by
    intro n hn
    obtain ⟨hp,hx⟩ := mem_filter.mp hn
    exact tree_witness hp hx ht
  unfold ratio fraction allStarts
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

/-- The full shares in the initial segment will be bounded separately
using convergence. -/
theorem block_transfer (r : ℕ) :
    (∑ t ∈ range (16*r), Inverse.mass t) ≤
      (∑ j ∈ range r, share (2^j)) + blockSum allStarts r + 2 := by
  let S := Inverse.treePrefix (16*r)
  have hc : ∀ n ∈ S, 1 < n ∧ n ≤ 2^(16*r+1) :=
    fun _ hn => ⟨lt_trans (by decide : 1 < 2) (Inverse.prefix_gt_two hn), tree_cutoff hn⟩
  have ht : 2 * (16*r) ≤ 32*r := by omega
  have hu : ratio S (16*r+1) ≤ 1 :=
    (ratio_time (16*r) (32*r) _ ht).trans (all_fraction_le_one _ _)
  have hs : (∑ j ∈ range (16*r+1), ratio S j) ≤
      (∑ j ∈ range r, share (2^j)) + blockSum allStarts r := by
    rw [show 16*r+1 = r+(15*r+1) by omega, sum_range_add]
    unfold blockSum
    exact add_le_add (sum_le_sum fun j _ => ratio_share (16*r) j)
      (sum_le_sum fun i _ => ratio_time (16*r) (32*r) (r+i) ht)
  rw [← tree_mass_sum]
  exact (reciprocal_bound S (16*r+1) hc).trans
    (add_le_add hs (show 2 * ratio S (16*r+1) ≤ 2 by linarith only [hu]))

end CollatzDeltaOne.ShortCut.Prefix
