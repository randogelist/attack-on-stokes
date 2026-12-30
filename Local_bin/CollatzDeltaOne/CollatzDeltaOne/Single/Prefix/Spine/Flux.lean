import CollatzDeltaOne.Spine.Witness
import CollatzDeltaOne.Spine.Telescope

/-! Every child of a site at most b lies below the doubled cutoff.
The root 4 contributes separately because its image is 2. -/
namespace CollatzDeltaOne.Single.Prefix
open Finset CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def low (b t : ℕ) : ℝ :=
  ∑ n ∈ (Inverse.treePrefix t).filter (fun n => n ≤ b), (n : ℝ)⁻¹

theorem low_nonneg (b t : ℕ) : 0 ≤ low b t :=
  sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)

theorem flux (b t : ℕ) (hb : 2 ≤ b) :
    low b t + Inverse.mass t -
      (∑ n ∈ (Inverse.treePrefix t).filter (fun n => b < n), Inverse.d n) ≤
      low (2*b) (t+1) := by
  let s := (Inverse.treePrefix t).filter (fun n => n ≤ b)
  let u := (Inverse.treePrefix t).filter (fun n => b < n)
  have hsplit : (∑ n ∈ Inverse.treePrefix t, Inverse.d n) =
      (∑ n ∈ s, Inverse.d n) + ∑ n ∈ u, Inverse.d n := by
    have he : Inverse.treePrefix t = s ∪ u := by
      ext n
      simp only [s, u, mem_union, mem_filter]
      by_cases hn : n ≤ b
      · simp [hn, not_lt.mpr hn]
      · simp [hn, lt_of_not_ge hn]
    have hd : Disjoint s u := by
      refine disjoint_left.mpr ?_
      intro n hn hu
      exact (not_lt_of_ge (mem_filter.mp hn).2) (mem_filter.mp hu).2
    rw [he, sum_union hd]
  have hdis : Set.PairwiseDisjoint (↑s : Set ℕ) Inverse.children := by
    intro x _ y _ hxy
    refine disjoint_left.mpr ?_
    intro n hx hy
    exact hxy (((Inverse.mem_children_iff _ _).mp hx).symm.trans
      ((Inverse.mem_children_iff _ _).mp hy))
  have hroot : 4 ∉ s.biUnion Inverse.children := by
    intro h
    obtain ⟨y,hy,hn⟩ := mem_biUnion.mp h
    have hp := Inverse.prefix_gt_two (mem_filter.mp hy).1
    have he : 2 = y := (Inverse.mem_children_iff y 4).mp hn
    omega
  have hsub : insert 4 (s.biUnion Inverse.children) ⊆
      (Inverse.treePrefix (t+1)).filter (fun n => n ≤ 2*b) := by
    intro n hn
    rcases mem_insert.mp hn with rfl | hc
    · refine mem_filter.mpr ⟨(Inverse.mem_prefix_iff _ _).mpr ?_, by omega⟩
      exact ⟨0, Nat.succ_pos t, (Inverse.mem_layer_iff 0 4).mpr rfl⟩
    obtain ⟨y,hy,hny⟩ := mem_biUnion.mp hc
    obtain ⟨ht,hle⟩ := mem_filter.mp hy
    obtain ⟨j,hj,hjy⟩ := (Inverse.mem_prefix_iff t y).mp ht
    refine mem_filter.mpr ⟨(Inverse.mem_prefix_iff _ _).mpr ?_, ?_⟩
    · refine ⟨j+1, Nat.succ_lt_succ hj, ?_⟩
      rw [Inverse.layer_succ]
      exact mem_biUnion.mpr ⟨y,hjy,hny⟩
    · have he := (Inverse.mem_children_iff y n).mp hny
      unfold H at he
      split at he <;> omega
  change (∑ n ∈ s, (n : ℝ)⁻¹) + Inverse.mass t - (∑ n ∈ u, Inverse.d n) ≤ _
  calc
    _ = ∑ n ∈ insert 4 (s.biUnion Inverse.children), (n : ℝ)⁻¹ := by
      rw [Inverse.telescope, hsplit, sum_insert hroot, sum_biUnion hdis]
      simp only [Inverse.children_reciprocal, sum_add_distrib]
      rw [show ((4 : ℕ) : ℝ)⁻¹ = (1 : ℝ)/4 by norm_num]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))

end CollatzDeltaOne.Single.Prefix
