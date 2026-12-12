import KTheta6N.Spine.P5Middle

/-!
Finite cutoff identities for the middle-prime greedy construction.

These proof bodies are candidates for the external Lean 4.33.0 build.
They do not establish the selected-slot injection, root counts or
`CustomChain.MiddleCoefficients`.
-/

open Finset
open scoped BigOperators

namespace KTheta.Phase6Middle

noncomputable section

/-- Every class multiplicity is nondecreasing as the greedy allocation
advances. -/
theorem greedyCounts_mono (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j k c : ℕ) (hjk : j ≤ k) :
    Phase5Middle.greedyCounts s hs alpha e j c ≤
      Phase5Middle.greedyCounts s hs alpha e k c := by
  induction k generalizing j with
  | zero =>
      have hj : j = 0 := by omega
      subst j
      exact le_rfl
  | succ k ih =>
      by_cases hj : j ≤ k
      · have h := ih j hj
        rw [Phase5Middle.greedyCounts_succ]
        omega
      · have heq : j = k+1 := by omega
        subst j
        exact le_rfl

/-- The class and its within-class index identify the occurrence selected
at one greedy step. -/
def chosenSlot (s : Finset ℕ) (hs : s.Nonempty) (alpha e : ℕ → ℤ)
    (j : ℕ) : ℕ × ℕ :=
  let c := Phase5Middle.greedyClass s hs alpha e j
  (c, Phase5Middle.greedyCounts s hs alpha e j c)

theorem chosenSlot_index_strict (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j k : ℕ) (hjk : j < k)
    (hc : Phase5Middle.greedyClass s hs alpha e j =
      Phase5Middle.greedyClass s hs alpha e k) :
    Phase5Middle.greedyCounts s hs alpha e j
        (Phase5Middle.greedyClass s hs alpha e j) <
      Phase5Middle.greedyCounts s hs alpha e k
        (Phase5Middle.greedyClass s hs alpha e k) := by
  have hstep : Phase5Middle.greedyCounts s hs alpha e (j+1)
      (Phase5Middle.greedyClass s hs alpha e j) =
        Phase5Middle.greedyCounts s hs alpha e j
          (Phase5Middle.greedyClass s hs alpha e j) + 1 := by
    rw [Phase5Middle.greedyCounts_succ]
    simp
  have hmono := greedyCounts_mono s hs alpha e (j+1) k
    (Phase5Middle.greedyClass s hs alpha e j) (by omega)
  rw [← hc]
  omega

/-- No occurrence can be selected twice, even when different slots have
equal integer values. -/
theorem chosenSlot_injective (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) : Function.Injective (chosenSlot s hs alpha e) := by
  intro j k heq
  have hc : Phase5Middle.greedyClass s hs alpha e j =
      Phase5Middle.greedyClass s hs alpha e k := by
    exact congrArg Prod.fst heq
  have hi : Phase5Middle.greedyCounts s hs alpha e j
      (Phase5Middle.greedyClass s hs alpha e j) =
      Phase5Middle.greedyCounts s hs alpha e k
        (Phase5Middle.greedyClass s hs alpha e k) := by
    exact congrArg Prod.snd heq
  rcases lt_trichotomy j k with hlt | he | hgt
  · have h := chosenSlot_index_strict s hs alpha e j k hlt hc
    omega
  · exact he
  · have h := chosenSlot_index_strict s hs alpha e k j hgt hc.symm
    omega

/-- The number of positive slots in the frozen profile is nonnegative,
including for a negative offset. -/
theorem slotCount_nonneg (n p c : ℕ) :
    0 ≤ Normalization.Profile.middleSlotCount n p c := by
  unfold Normalization.Profile.middleSlotCount
  exact le_max_left _ _

/-- The frozen slot count selects exactly the positive terms of the
arithmetic progression, for both the zero and ordinary class. -/
theorem positive_slot_iff (n p c l : ℕ) :
    0 < Normalization.Profile.middleOffset n p c -
      2 * Normalization.Profile.classScale c * (l : ℤ) ↔
    (l : ℤ) < Normalization.Profile.middleSlotCount n p c := by
  unfold Normalization.Profile.middleSlotCount Normalization.Profile.classScale
  by_cases hc : c = 0
  · simp only [hc, if_true]
    omega
  · simp only [hc, if_false]
    omega

/-- A greedy selection below the frozen level lies in its class's finite
positive-slot range. The converse and the global sum bound are not asserted. -/
theorem frozen_chosenSlot_below_cutoff (n p j : ℕ)
    (hj : Phase5Middle.frozenValue n p j < Normalization.Profile.middleLevel n p) :
    let s := Finset.range (p/2+1)
    let hs := Phase5Middle.middle_classes_nonempty p
    let z := chosenSlot s hs (Normalization.Profile.alpha n p)
      Normalization.Profile.classScale j
    z.1 ∈ s ∧ z.2 < (Normalization.Profile.middleSlotCount n p z.1).toNat := by
  dsimp only
  let s := Finset.range (p/2+1)
  let hs := Phase5Middle.middle_classes_nonempty p
  let alpha := Normalization.Profile.alpha n p
  let e := Normalization.Profile.classScale
  let c := Phase5Middle.greedyClass s hs alpha e j
  let l := Phase5Middle.greedyCounts s hs alpha e j c
  have hc : c ∈ s := Phase5Middle.greedyClass_mem s hs alpha e j
  have hv : Phase5Middle.frozenValue n p j = e c * (alpha c + 2*(l : ℤ)) := by
    rfl
  have heq : Normalization.Profile.middleOffset n p c - 2*e c*(l : ℤ) =
      Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j := by
    rw [hv]
    unfold Normalization.Profile.middleOffset
    change Normalization.Profile.middleLevel n p - e c * alpha c -
      2*e c*(l : ℤ) = _
    ring
  have hpos : 0 < Normalization.Profile.middleOffset n p c - 2*e c*(l : ℤ) := by
    rw [heq]
    omega
  have hlt : (l : ℤ) < Normalization.Profile.middleSlotCount n p c :=
    (positive_slot_iff n p c l).mp hpos
  have hnat : (l : ℤ) < ((Normalization.Profile.middleSlotCount n p c).toNat : ℤ) := by
    simpa only [Int.toNat_of_nonneg (slotCount_nonneg n p c)] using hlt
  have hnat' : l < (Normalization.Profile.middleSlotCount n p c).toNat := by
    exact_mod_cast hnat
  exact ⟨hc, hnat'⟩

/-- Every slot indexed before the frozen cutoff has nonnegative deficit. -/
theorem cutoff_slots_nonneg (n p c l : ℕ)
    (hl : l ∈ Finset.range (Normalization.Profile.middleSlotCount n p c).toNat) :
    0 ≤ Normalization.Profile.middleOffset n p c -
      2 * Normalization.Profile.classScale c * (l : ℤ) := by
  have hcount := slotCount_nonneg n p c
  have hlt : (l : ℤ) < Normalization.Profile.middleSlotCount n p c := by
    have h : (l : ℤ) <
        ((Normalization.Profile.middleSlotCount n p c).toNat : ℤ) := by
      exact_mod_cast (Finset.mem_range.mp hl)
    simpa only [Int.toNat_of_nonneg hcount] using h
  exact le_of_lt ((positive_slot_iff n p c l).mpr hlt)

/-- The frozen closed formula is the actual sum of positive slot deficits,
with no assumption on the sign of the offset. -/
theorem middleDeficit_eq_slot_sum (n p c : ℕ) :
    Normalization.Profile.middleDeficit n p c =
      ∑ l ∈ Finset.range (Normalization.Profile.middleSlotCount n p c).toNat,
        max 0 (Normalization.Profile.middleOffset n p c -
          2 * Normalization.Profile.classScale c * (l : ℤ)) := by
  have hcount := slotCount_nonneg n p c
  have hsum := Phase2Middle.selected_deficit_sum
    (Normalization.Profile.middleOffset n p c)
    (Normalization.Profile.classScale c)
    (Normalization.Profile.middleSlotCount n p c).toNat
    (fun l hl => cutoff_slots_nonneg n p c l hl)
  rw [hsum]
  unfold Normalization.Profile.middleDeficit
  rw [Int.toNat_of_nonneg hcount]

end
end KTheta.Phase6Middle
