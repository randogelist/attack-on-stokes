import KTheta6N.Spine.P10Middle

/-!
Finite root-count preparation for the actual frozen middle rows. These
are uncompiled candidates. They simplify the existing multisets and split
their filtered cardinalities; they do not prove the residue-class counting
identity or `CustomChain.MiddleCoefficients`.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Frontier.Middle

/-- In each frozen greedy row the class multiplicities sum to the degree,
so the artificial padding by zero roots vanishes identically. -/
theorem frozen_rowRoots_eq_classRoots (n p j : ℕ) :
    Phase9Middle.rowRoots (Finset.range (p/2+1))
      (Phase5Middle.frozenCounts n p j) j =
    Phase9Middle.classRoots (Finset.range (p/2+1))
      (Phase5Middle.frozenCounts n p j) := by
  unfold Phase9Middle.rowRoots
  rw [Phase5Middle.frozenCounts_sum]
  simp only [Nat.sub_self, Multiset.replicate_zero, zero_add]

/-- The full entry root multiset consists exactly of the five copies of the
fixed denominator roots and the two class-root multisets. -/
theorem entryRoots_eq_frozen_classes (n p : ℕ) (a b : Fin (6*n)) :
    Phase9Middle.entryRoots n p a b =
      (∑ _ ∈ Finset.range 5, Phase9Middle.DRoots n) +
      Phase9Middle.classRoots (Finset.range (p/2+1))
        (Phase5Middle.frozenCounts n p a.val) +
      Phase9Middle.classRoots (Finset.range (p/2+1))
        (Phase5Middle.frozenCounts n p b.val) := by
  unfold Phase9Middle.entryRoots
  rw [frozen_rowRoots_eq_classRoots, frozen_rowRoots_eq_classRoots]

/-- This identity isolates the three filtered counts which must be matched
to the actual residue-class occupancy and frozen row multiplicities. -/
theorem entryRoots_filter_card (n p : ℕ) (a b : Fin (6*n)) (z : ZMod p) :
    ((Phase9Middle.entryRoots n p a b).filter
      fun γ : ℤ => (γ : ZMod p) = z).card =
    (((∑ _ ∈ Finset.range 5, Phase9Middle.DRoots n) : Multiset ℤ).filter
      fun γ : ℤ => (γ : ZMod p) = z).card +
    ((Phase9Middle.classRoots (Finset.range (p/2+1))
      (Phase5Middle.frozenCounts n p a.val)).filter
      fun γ : ℤ => (γ : ZMod p) = z).card +
    ((Phase9Middle.classRoots (Finset.range (p/2+1))
      (Phase5Middle.frozenCounts n p b.val)).filter
      fun γ : ℤ => (γ : ZMod p) = z).card := by
  rw [entryRoots_eq_frozen_classes]
  simp only [Multiset.filter_add, Multiset.card_add]

end KTheta.Frontier.Middle
end
