import CollatzDeltaOne.Positive.Prefix.Spine.Count
import CollatzDeltaOne.Spine.Witness

/-!
One integer works even before the asymptotic estimate starts. For each
finite maximum X we can also use one time budget for every Y ≤ X.
No information about the growth of that time budget is required.
-/
namespace CollatzDeltaOne.Positive.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

def Counts (K : ℕ) : Prop :=
  ∀ X : ℕ, X ≤ K * DensityCounts.count (CollatzDensity.Predecessor 1) (X+1)

def CommonTime (K : ℕ) : Prop :=
  ∀ X : ℕ, ∃ T : ℕ, ∀ Y : ℕ, Y ≤ X → Y ≤ K * (witnessed Y T).card

private theorem first_hit {X : ℕ} (hX : 0 < X) :
    1 ≤ DensityCounts.count (CollatzDensity.Predecessor 1) (X+1) := by
  change 1 ≤ DensityCounts.count hit (X+1)
  rw [← hits_count]
  exact Finset.card_pos.mpr ⟨1, (mem_hits X 1).mpr ⟨hX, by decide, 0, rfl⟩⟩

theorem uniform_count {δ : ℝ} (hd : 0 < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∃ K : ℕ, 0 < K ∧ Counts K := by
  obtain ⟨k,hk,hl⟩ := eventual_count hd ht
  obtain ⟨B,hB⟩ := eventually_atTop.1 hl
  refine ⟨max k B, hk.trans_le (le_max_left _ _), ?_⟩
  intro X
  by_cases hx : B ≤ X
  · exact (hB X hx).trans (Nat.mul_le_mul_right _ (le_max_left k B))
  by_cases hz : 0 < X
  · exact (le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hx)) (le_max_right k B)).trans
      (Nat.le_mul_of_pos_right _ (first_hit hz))
  · exact (le_of_not_gt hz).trans (Nat.zero_le _)

theorem witnessed_subset (Y T : ℕ) : witnessed Y T ⊆ Inverse.hits Y := by
  intro n hn
  obtain ⟨hn,t,_,he⟩ := (mem_witnessed Y T n).mp hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  exact (mem_hits Y n).mpr ⟨hu,hl,t,he⟩

theorem all_times (X : ℕ) :
    ∃ T : ℕ, ∀ Y : ℕ, Y ≤ X → witnessed Y T = Inverse.hits Y := by
  obtain ⟨T,ht⟩ := witnessed_eq X
  refine ⟨T, ?_⟩
  intro Y hy
  apply Finset.ext
  intro n
  constructor
  · intro hn
    exact witnessed_subset Y T hn
  intro hn
  obtain ⟨hny,hh⟩ := (mem_hits Y n).mp hn
  have hnX : n ∈ witnessed X T := by
    rw [ht]
    exact (mem_hits X n).mpr ⟨hny.trans hy,hh⟩
  obtain ⟨_,hk⟩ := (mem_witnessed X T n).mp hnX
  exact (mem_witnessed Y T n).mpr ⟨Finset.mem_Icc.mpr ⟨hh.1,hny⟩,hk⟩

theorem counts_iff_common (K : ℕ) : Counts K ↔ CommonTime K := by
  constructor
  · intro h X
    obtain ⟨T,ht⟩ := all_times X
    refine ⟨T, ?_⟩
    intro Y hy
    rw [ht Y hy, hits_count]
    exact h Y
  · intro h X
    obtain ⟨T,ht⟩ := h X
    have hc := Finset.card_le_card (witnessed_subset X T)
    rw [hits_count] at hc
    exact (ht X le_rfl).trans (Nat.mul_le_mul_left K hc)

theorem positive_iff_common :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ K : ℕ, 0 < K ∧ CommonTime K := by
  constructor
  · rintro ⟨δ,hd,_,ht⟩
    obtain ⟨K,hK,h⟩ := uniform_count hd ht
    exact ⟨K,hK,(counts_iff_common K).mp h⟩
  · rintro ⟨K,hK,h⟩
    obtain ⟨δ,_,hu,ht⟩ := prefix_limit
    have ht' : Tendsto share atTop (𝓝 δ) := ht
    refine ⟨δ,positive_of_eventual_count ht' ?_,hu,ht⟩
    exact ⟨K,hK,Eventually.of_forall ((counts_iff_common K).mpr h)⟩

#print axioms CollatzDeltaOne.Positive.Prefix.positive_iff_common

end CollatzDeltaOne.Positive.Prefix
