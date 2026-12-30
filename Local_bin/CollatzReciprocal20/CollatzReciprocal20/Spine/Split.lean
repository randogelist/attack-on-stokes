import CollatzReciprocal20.Spine.Residue

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP ConditionalClosure
open scoped Classical

private theorem split_tail_step {B n : ℕ} (ht : OrbitTail B n) :
    OrbitTail B (H n) := by
  change OrbitTail B (orbit 1 n)
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (ht.2 1), ?_⟩
  intro i
  rw [← orbit_add]
  exact ht.2 (i + 1)

/-- Even survivors inject into the left sample. Odd survivors inject into
the residue class two modulo three in the right sample. -/
theorem split_survivors (j X : ℕ) :
    (survivors j X).card ≤ (survivors j (left X)).card +
      (two (survivors j (right X))).card := by
  let e := (survivors j X).filter (fun n => n % 2 = 0)
  let o := (survivors j X).filter (fun n => n % 2 ≠ 0)
  have hcover : survivors j X ⊆ e ∪ o := by
    intro n hn
    apply mem_union.mpr
    by_cases h : n % 2 = 0
    · exact Or.inl (mem_filter.mpr ⟨hn, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hn, h⟩)
  have he : e.card ≤ (survivors j (left X)).card := by
    refine Finset.card_le_card_of_injOn H ?_ ?_
    · intro n hn
      change n ∈ e at hn
      obtain ⟨hs, hp⟩ := mem_filter.mp hn
      obtain ⟨hi, ht⟩ := mem_filter.mp hs
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      change H n ∈ survivors j (left X)
      refine mem_filter.mpr ⟨mem_Icc.mpr ?_, split_tail_step ht⟩
      unfold H left
      rw [if_pos hp]
      omega
    · intro a ha b hb hab
      change a ∈ e at ha
      change b ∈ e at hb
      have hpa := (mem_filter.mp ha).2
      have hpb := (mem_filter.mp hb).2
      unfold H at hab
      rw [if_pos hpa, if_pos hpb] at hab
      omega
  have ho : o.card ≤ (two (survivors j (right X))).card := by
    refine Finset.card_le_card_of_injOn H ?_ ?_
    · intro n hn
      change n ∈ o at hn
      obtain ⟨hs, hp⟩ := mem_filter.mp hn
      obtain ⟨hi, ht⟩ := mem_filter.mp hs
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      change H n ∈ two (survivors j (right X))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ?_, split_tail_step ht⟩, ?_⟩
      · unfold H right
        rw [if_neg hp]
        omega
      · unfold H
        rw [if_neg hp]
        omega
    · intro a ha b hb hab
      change a ∈ o at ha
      change b ∈ o at hb
      have hpa := (mem_filter.mp ha).2
      have hpb := (mem_filter.mp hb).2
      unfold H at hab
      rw [if_neg hpa, if_neg hpb] at hab
      omega
  exact (card_le_card hcover).trans ((card_union_le e o).trans (Nat.add_le_add he ho))

end CollatzRS20
