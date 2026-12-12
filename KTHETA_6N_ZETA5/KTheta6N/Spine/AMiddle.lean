import KTheta6N.Spine.FMiddle

/-!
Concrete counting support for the frozen middle-prime root multisets. These
are candidate proof bodies only: no Lean execution or axiom audit has been
performed. The pole-class count and modular representative geometry needed
for `ClassRootLowerBound` are still separate obligations.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace KTheta.Advance.Middle

/-- The multiplicity of a residue in a class-root multiset is the sum of the
actual frozen class multiplicities over representatives in that residue. -/
theorem classRoots_filter_card (s : Finset ℕ) (m : ℕ → ℕ) (p : ℕ) (z : ZMod p) :
    ((Phase9Middle.classRoots s m).filter
      fun γ : ℤ => (γ : ZMod p) = z).card =
    ∑ c ∈ s, if ((c : ℤ) : ZMod p) = z then m c else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Phase9Middle.classRoots]
  | @insert c s hc ih =>
      simp only [Phase9Middle.classRoots, Finset.sum_insert hc,
        Multiset.filter_add, Multiset.card_add] at *
      by_cases h : ((c : ℤ) : ZMod p) = z
      · have h' : (c : ZMod p) = z := by
          simpa only [Int.cast_natCast] using h
        have hf : (Multiset.replicate (m c) (c : ℤ)).filter
            (fun γ : ℤ => (γ : ZMod p) = z) = Multiset.replicate (m c) (c : ℤ) := by
          apply Multiset.filter_eq_self.mpr
          intro a ha
          rw [Multiset.eq_of_mem_replicate ha]
          exact h
        rw [hf]
        simp [h, h', ih]
      · have h' : (c : ZMod p) ≠ z := by
          simpa only [Int.cast_natCast] using h
        have hf : (Multiset.replicate (m c) (c : ℤ)).filter
            (fun γ : ℤ => (γ : ZMod p) = z) = 0 := by
          apply Multiset.filter_eq_nil.mpr
          intro a ha
          rw [Multiset.eq_of_mem_replicate ha]
          exact h
        rw [hf]
        simp [h, h', ih]

/-- Every represented class contributes all of its multiplicity to the
filtered count for its actual residue. -/
theorem classRoots_filter_lower (s : Finset ℕ) (m : ℕ → ℕ) (p c : ℕ)
    (hc : c ∈ s) :
    m c ≤ ((Phase9Middle.classRoots s m).filter
      fun γ : ℤ => (γ : ZMod p) = ((c : ℤ) : ZMod p)).card := by
  classical
  rw [classRoots_filter_card]
  calc
    m c = (if ((c : ℤ) : ZMod p) = ((c : ℤ) : ZMod p) then m c else 0) := by simp
    _ ≤ ∑ d ∈ s, if ((d : ℤ) : ZMod p) = ((c : ℤ) : ZMod p) then m d else 0 := by
      exact Finset.single_le_sum
        (f := fun d : ℕ => if ((d : ℤ) : ZMod p) = ((c : ℤ) : ZMod p) then m d else 0)
        (fun d hd => Nat.zero_le _) hc

/-- The denominator-root residue count is exactly a finite count of the
actual integer indices 1 through n. -/
theorem DRoots_filter_card (n p : ℕ) (z : ZMod p) :
    ((Phase9Middle.DRoots n).filter fun γ : ℤ => (γ : ZMod p) = z).card =
      ∑ c ∈ Finset.Icc 1 n, if ((c : ℤ) : ZMod p) = z then 1 else 0 := by
  rw [Phase9Middle.DRoots, classRoots_filter_card]

/-- The five copies of the denominator-root multiset contribute five times
its exact residue multiplicity. -/
theorem five_DRoots_filter_card (n p : ℕ) (z : ZMod p) :
    (((∑ _ ∈ Finset.range 5, Phase9Middle.DRoots n) : Multiset ℤ).filter
      fun γ : ℤ => (γ : ZMod p) = z).card =
    5 * ((Phase9Middle.DRoots n).filter fun γ : ℤ => (γ : ZMod p) = z).card := by
  classical
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Multiset.filter_add, Multiset.filter_zero, Multiset.card_add, Multiset.card_zero]
  omega

/-- The frozen entry's residue count decomposes into the explicit denominator
multiplicity and the two actual greedy row-class counts. -/
theorem entryRoots_filter_card_explicit (n p : ℕ) (a b : Fin (6*n)) (z : ZMod p) :
    ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = z).card =
      5 * ((Phase9Middle.DRoots n).filter fun γ : ℤ => (γ : ZMod p) = z).card +
      (∑ c ∈ Finset.range (p/2+1),
        if ((c : ℤ) : ZMod p) = z then Phase5Middle.frozenCounts n p a.val c else 0) +
      (∑ c ∈ Finset.range (p/2+1),
        if ((c : ℤ) : ZMod p) = z then Phase5Middle.frozenCounts n p b.val c else 0) := by
  rw [Frontier.Middle.entryRoots_filter_card, five_DRoots_filter_card,
    classRoots_filter_card, classRoots_filter_card]

/-- A chosen actual class contributes its full multiplicity from both rows,
in addition to the five denominator-root contributions. -/
theorem entryRoots_class_lower (n p c : ℕ) (a b : Fin (6*n))
    (hc : c ∈ Finset.range (p/2+1)) :
    5 * ((Phase9Middle.DRoots n).filter
      fun γ : ℤ => (γ : ZMod p) = ((c : ℤ) : ZMod p)).card +
      Phase5Middle.frozenCounts n p a.val c +
      Phase5Middle.frozenCounts n p b.val c ≤
    ((Phase9Middle.entryRoots n p a b).filter
      fun γ : ℤ => (γ : ZMod p) = ((c : ℤ) : ZMod p)).card := by
  rw [Frontier.Middle.entryRoots_filter_card, five_DRoots_filter_card]
  have ha := classRoots_filter_lower (Finset.range (p/2+1))
    (Phase5Middle.frozenCounts n p a.val) p c hc
  have hb := classRoots_filter_lower (Finset.range (p/2+1))
    (Phase5Middle.frozenCounts n p b.val) p c hc
  omega

end KTheta.Advance.Middle
end
