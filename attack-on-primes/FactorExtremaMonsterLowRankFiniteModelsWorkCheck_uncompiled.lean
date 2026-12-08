import FactorExtremaMonsterLowRankFiniteModels_uncompiled

/-!
# Uncompiled work check for the low-rank finite-model atlas

This target forces elaboration of the generic cardinality-to-`Fin` transport,
the rank-one, rank-two prime-power, rank-three prime-power, rank-three mixed,
and rank-three squarefree finite models, as well as the universal atlas and its
terminal root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace LowRankFiniteModelsWorkCheck

example {α : Type*} [Fintype α] (k : ℕ)
    (hCard : Fintype.card α = k) : α ≃ Fin k :=
  fintypeEquivFinOfCard k hCard

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 1) :
    PeelPath n ≃ Fin 1 :=
  rankOnePeelPathEquivFinOne n hn hOmega

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 1) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  rankOneWellFoundedPeelPathEquivFinOne n hn hOmega

example (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    PeelPath n ≃ Fin 1 :=
  rankTwoPrimePowerPeelPathEquivFinOne n hPrimePower

example (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  rankTwoPrimePowerWellFoundedEquivFinOne n hPrimePower

example (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    PeelPath n ≃ Fin 1 :=
  rankThreePrimePowerPeelPathEquivFinOne n hPrimePower

example (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  rankThreePrimePowerWellFoundedEquivFinOne n hPrimePower

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    PeelPath n ≃ Fin 3 :=
  rankThreeMixedPeelPathEquivFinThree n hn hOmega hMixed

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    WellFoundedPeelPath n ≃ Fin 3 :=
  rankThreeMixedWellFoundedEquivFinThree n hn hOmega hMixed

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    PeelPath n ≃ Fin 6 :=
  rankThreeSquarefreePeelPathEquivFinSix
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    WellFoundedPeelPath n ≃ Fin 6 :=
  rankThreeSquarefreeWellFoundedEquivFinSix
    n hn hOmega hSquarefree

example : UniversalLowRankFiniteModelTheory :=
  MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_ROOT

example : MonsterLowRankFiniteModelTerminalPackage :=
  MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_TERMINAL_ROOT

example : MonsterRankThreeOrbitTerminalPackage := by
  have h := MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_TERMINAL_ROOT
  exact h.rankThreeOrbitTerminal

end LowRankFiniteModelsWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.fintypeEquivFinOfCard
#check @FactorExtrema.Monster.rankOnePeelPathEquivFinOne
#check @FactorExtrema.Monster.rankOneWellFoundedPeelPathEquivFinOne
#check @FactorExtrema.Monster.rankTwoPrimePowerPeelPathEquivFinOne
#check @FactorExtrema.Monster.rankTwoPrimePowerWellFoundedEquivFinOne
#check @FactorExtrema.Monster.rankThreePrimePowerPeelPathEquivFinOne
#check @FactorExtrema.Monster.rankThreePrimePowerWellFoundedEquivFinOne
#check @FactorExtrema.Monster.rankThreeMixedPeelPathEquivFinThree
#check @FactorExtrema.Monster.rankThreeMixedWellFoundedEquivFinThree
#check @FactorExtrema.Monster.rankThreeSquarefreePeelPathEquivFinSix
#check @FactorExtrema.Monster.rankThreeSquarefreeWellFoundedEquivFinSix
#check @FactorExtrema.Monster.UniversalLowRankFiniteModelTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_ROOT
#check @FactorExtrema.Monster.MonsterLowRankFiniteModelTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.fintypeEquivFinOfCard
#print axioms FactorExtrema.Monster.rankOnePeelPathEquivFinOne
#print axioms FactorExtrema.Monster.rankOneWellFoundedPeelPathEquivFinOne
#print axioms FactorExtrema.Monster.rankTwoPrimePowerPeelPathEquivFinOne
#print axioms FactorExtrema.Monster.rankTwoPrimePowerWellFoundedEquivFinOne
#print axioms FactorExtrema.Monster.rankThreePrimePowerPeelPathEquivFinOne
#print axioms FactorExtrema.Monster.rankThreePrimePowerWellFoundedEquivFinOne
#print axioms FactorExtrema.Monster.rankThreeMixedPeelPathEquivFinThree
#print axioms FactorExtrema.Monster.rankThreeMixedWellFoundedEquivFinThree
#print axioms FactorExtrema.Monster.rankThreeSquarefreePeelPathEquivFinSix
#print axioms FactorExtrema.Monster.rankThreeSquarefreeWellFoundedEquivFinSix
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_TERMINAL_ROOT
