import KTheta6N.Spine.P6Middle

/-!
Candidate finite-sum assembly for the frozen greedy cutoff.  The definitions
use the actual finite set of positive slots and the actual greedy allocator.
This source has not been compiled.  The modular root counts and the final
middle coefficient theorem remain separate obligations.
-/

open Finset
open scoped BigOperators

namespace KTheta.Phase7Middle
noncomputable section

def classes (p : ℕ) : Finset ℕ := Finset.range (p/2+1)

def positiveSlots (n p : ℕ) : Finset (ℕ × ℕ) :=
  (classes p).biUnion fun c =>
    (Finset.range (Normalization.Profile.middleSlotCount n p c).toNat).image
      (fun l => (c,l))

def deficit (n p : ℕ) (z : ℕ × ℕ) : ℤ :=
  max 0 (Normalization.Profile.middleOffset n p z.1 -
    2 * Normalization.Profile.classScale z.1 * (z.2 : ℤ))

theorem deficit_nonneg (n p : ℕ) (z : ℕ × ℕ) : 0 ≤ deficit n p z :=
  le_max_left _ _

/-- The finite slot set has exactly the frozen total deficit. -/
theorem positiveSlots_sum (n p : ℕ) :
    (∑ z ∈ positiveSlots n p, deficit n p z) =
      ∑ c ∈ classes p, Normalization.Profile.middleDeficit n p c := by
  unfold positiveSlots
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    simpa only [deficit] using (Phase6Middle.middleDeficit_eq_slot_sum n p c).symm
  · intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, hzb⟩ := Finset.mem_image.mp hz2
    have he : (c,a) = (d,b) := hza.trans hzb.symm
    exact hcd (Prod.mk.inj he).1

def choice (n p j : ℕ) : ℕ × ℕ :=
  Phase6Middle.chosenSlot (classes p) (Phase5Middle.middle_classes_nonempty p)
    (Normalization.Profile.alpha n p) Normalization.Profile.classScale j

theorem choice_injective (n p : ℕ) : Function.Injective (choice n p) :=
  Phase6Middle.chosenSlot_injective _ _ _ _

theorem choice_mem_positiveSlots (n p j : ℕ)
    (hj : Phase5Middle.frozenValue n p j < Normalization.Profile.middleLevel n p) :
    choice n p j ∈ positiveSlots n p := by
  have hm := Phase6Middle.frozen_chosenSlot_below_cutoff n p j hj
  change (choice n p j).1 ∈ classes p ∧
    (choice n p j).2 <
      (Normalization.Profile.middleSlotCount n p (choice n p j).1).toNat at hm
  unfold positiveSlots
  apply Finset.mem_biUnion.mpr
  refine ⟨(choice n p j).1, hm.1, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(choice n p j).2, Finset.mem_range.mpr hm.2, ?_⟩
  cases choice n p j
  rfl

theorem choice_deficit (n p j : ℕ) : deficit n p (choice n p j) =
    max 0 (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j) := by
  unfold deficit choice Phase6Middle.chosenSlot Phase5Middle.frozenValue
    Phase5Middle.greedyValue Phase5Middle.slotValue Normalization.Profile.middleOffset
  dsimp only
  simp only [classes, Nat.add_comm] <;> congr 1 <;> ring

/-- The actual greedy values satisfy the frozen total-deficit inequality. -/
theorem frozen_deficit_bound (n p : ℕ) :
    (∑ j ∈ Finset.range (6*n),
       max 0 (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j)) ≤
      ∑ c ∈ classes p, Normalization.Profile.middleDeficit n p c := by
  let selected := (Finset.range (6*n)).filter
    (fun j => Phase5Middle.frozenValue n p j < Normalization.Profile.middleLevel n p)
  have hsub : selected.image (choice n p) ⊆ positiveSlots n p := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact choice_mem_positiveSlots n p j (Finset.mem_filter.mp hj).2
  have hsum : (∑ j ∈ Finset.range (6*n),
      max 0 (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j)) =
      ∑ z ∈ selected.image (choice n p), deficit n p z := by
    calc
      _ = ∑ j ∈ selected,
          max 0 (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro j hj hnot
            have hnot' : ¬ Phase5Middle.frozenValue n p j <
                Normalization.Profile.middleLevel n p := by
              intro hlt
              exact hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩)
            exact max_eq_left (by omega)
      _ = ∑ j ∈ selected, deficit n p (choice n p j) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact (choice_deficit n p j).symm
      _ = _ := by
            symm
            exact Finset.sum_image (fun a _ b _ hab => choice_injective n p hab)
  rw [hsum, ← positiveSlots_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro z hz hnot
    exact deficit_nonneg n p z)

end
end KTheta.Phase7Middle
