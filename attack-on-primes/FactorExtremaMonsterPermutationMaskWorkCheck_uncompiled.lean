import FactorExtremaMonsterPermutationMask_uncompiled

/-!
# Uncompiled work check for the position-mask reduction

This target forces elaboration of the finite distinct-permutation subtype, the
finite mask subtype, its exact binomial cardinality, the structural mask bridge,
and every implication from that bridge through the filter recurrence to the
universal Monster multinomial count.

No mask-equivalence inhabitant is introduced.  The filename is deliberately
marked `_uncompiled`; no native Lean or Lake execution has been performed.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace PermutationMaskWorkCheck

example {α : Type*} [DecidableEq α] (l : List α) :
    Fintype.card (DistinctPermutationOrbit l) =
      distinctPermutationCount l :=
  distinctPermutationOrbit_card_eq_count l

example (n k : ℕ) :
    Fintype.card (PositionMask n k) = n.choose k :=
  positionMask_card_eq_choose n k

example {α : Type*} [DecidableEq α]
    (bridge : DistinctPermutationMaskEquivBridge α) :
    DistinctPermutationFilterRecurrence α :=
  distinctPermutationFilterRecurrence_of_maskEquiv bridge

example {α : Type*} [DecidableEq α]
    (bridge : DistinctPermutationMaskEquivBridge α) :
    DistinctPermutationCountTheorem α :=
  distinctPermutationCountTheorem_of_maskEquiv bridge

example (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    MultinomialEnumerationBridge :=
  multinomialEnumerationBridge_of_maskEquiv bridge

example (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    UniversalMultinomialPermutationCountTheory :=
  MONSTER_THEOREM_MULTINOMIAL_FROM_MASK_EQUIV bridge

example (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    MonsterPermutationMaskPackage :=
  MONSTER_THEOREM_PERMUTATION_MASK_ROOT bridge

example (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    MonsterExtremalCountTerminalPackage := by
  have h := MONSTER_THEOREM_PERMUTATION_MASK_ROOT bridge
  exact h.extremalCountTerminal

end PermutationMaskWorkCheck
end Monster
end FactorExtrema

#synth Fintype (FactorExtrema.Monster.PositionMask 5 2)
#synth Fintype
  (FactorExtrema.Monster.DistinctPermutationOrbit ([2, 2, 3] : List ℕ))

#check @FactorExtrema.Monster.DistinctPermutationOrbit
#check @FactorExtrema.Monster.PositionMask
#check @FactorExtrema.Monster.distinctPermutationOrbit_card_eq_count
#check @FactorExtrema.Monster.positionMask_card_eq_choose
#check @FactorExtrema.Monster.DistinctPermutationMaskEquivBridge
#check @FactorExtrema.Monster.distinctPermutationFilterRecurrence_of_maskEquiv
#check @FactorExtrema.Monster.distinctPermutationCountTheorem_of_maskEquiv
#check @FactorExtrema.Monster.multinomialEnumerationBridge_of_maskEquiv
#check @FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_FROM_MASK_EQUIV
#check @FactorExtrema.Monster.MonsterPermutationMaskPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_MASK_ROOT

#print axioms FactorExtrema.Monster.distinctPermutationOrbit_card_eq_count
#print axioms FactorExtrema.Monster.positionMask_card_eq_choose
#print axioms FactorExtrema.Monster.distinctPermutationFilterRecurrence_of_maskEquiv
#print axioms FactorExtrema.Monster.distinctPermutationCountTheorem_of_maskEquiv
#print axioms FactorExtrema.Monster.multinomialEnumerationBridge_of_maskEquiv
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_FROM_MASK_EQUIV
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_MASK_ROOT
