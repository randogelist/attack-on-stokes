import FactorExtremaMonsterRankTwoExactOrbit_uncompiled

/-!
# Uncompiled work check for the exact rank-two Boolean orbit

This target forces elaboration of the generic finite two-point exhaustion lemma,
both canonical path-exhaustion theorems, both explicit Boolean equivalences,
the four endpoint-coordinate readouts, and the terminal exact-orbit root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace RankTwoExactOrbitWorkCheck

example {α : Type*} [Fintype α]
    (hCard : Fintype.card α = 2)
    {left right value : α} (hNe : left ≠ right) :
    value = left ∨ value = right :=
  eq_left_or_right_of_fintype_card_eq_two hCard hNe

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n)
    (path : PeelPath n) :
    path = leastPeelPath hn ∨ path = greatestPeelPath hn :=
  rankTwo_squarefree_peelPath_eq_least_or_greatest
    n hn hOmega hSquarefree path

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n)
    (path : WellFoundedPeelPath n) :
    path = leastWellFoundedPeelPath hn ∨
      path = greatestWellFoundedPeelPath hn :=
  rankTwo_squarefree_wellFounded_eq_least_or_greatest
    n hn hOmega hSquarefree path

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    PeelPath n ≃ Bool :=
  rankTwoSquarefreePeelPathEquivBool n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    WellFoundedPeelPath n ≃ Bool :=
  rankTwoSquarefreeWellFoundedEquivBool n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree (leastPeelPath hn) = false :=
  rankTwoSquarefreePeelPathEquivBool_least
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree (greatestPeelPath hn) = true :=
  rankTwoSquarefreePeelPathEquivBool_greatest
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreeWellFoundedEquivBool
      n hn hOmega hSquarefree
        (leastWellFoundedPeelPath hn) = false :=
  rankTwoSquarefreeWellFoundedEquivBool_least
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreeWellFoundedEquivBool
      n hn hOmega hSquarefree
        (greatestWellFoundedPeelPath hn) = true :=
  rankTwoSquarefreeWellFoundedEquivBool_greatest
    n hn hOmega hSquarefree

example : UniversalRankTwoExactOrbitTheory :=
  MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_ROOT

example : MonsterRankTwoExactOrbitTerminalPackage :=
  MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT

example : MonsterRankTwoOrbitTerminalPackage := by
  have h := MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT
  exact h.rankTwoOrbitTerminal

end RankTwoExactOrbitWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.eq_left_or_right_of_fintype_card_eq_two
#check @FactorExtrema.Monster.rankTwo_squarefree_peelPath_eq_least_or_greatest
#check @FactorExtrema.Monster.rankTwo_squarefree_wellFounded_eq_least_or_greatest
#check @FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool
#check @FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool
#check @FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool_least
#check @FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool_greatest
#check @FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool_least
#check @FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool_greatest
#check @FactorExtrema.Monster.UniversalRankTwoExactOrbitTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_ROOT
#check @FactorExtrema.Monster.MonsterRankTwoExactOrbitTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.eq_left_or_right_of_fintype_card_eq_two
#print axioms FactorExtrema.Monster.rankTwo_squarefree_peelPath_eq_least_or_greatest
#print axioms FactorExtrema.Monster.rankTwo_squarefree_wellFounded_eq_least_or_greatest
#print axioms FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool
#print axioms FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool
#print axioms FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool_least
#print axioms FactorExtrema.Monster.rankTwoSquarefreePeelPathEquivBool_greatest
#print axioms FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool_least
#print axioms FactorExtrema.Monster.rankTwoSquarefreeWellFoundedEquivBool_greatest
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT
