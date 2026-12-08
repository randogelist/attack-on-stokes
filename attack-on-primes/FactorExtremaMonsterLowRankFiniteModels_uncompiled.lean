import FactorExtremaMonsterRankThreeOrbit_uncompiled

/-!
# Exact finite models for the low-rank factor-extrema path spaces

The preceding layers determine the complete finite cardinalities in every
multiplicity sector through arithmetic rank three.  This module turns those
cardinality identities into explicit finite-type equivalences.

The models are:

* rank one: `Fin 1`;
* rank-two prime-power sector: `Fin 1`;
* rank-two squarefree sector: the canonical endpoint-labelled `Bool` model;
* rank-three prime-power sector: `Fin 1`;
* rank-three mixed `2 + 1` sector: `Fin 3`;
* rank-three squarefree sector: `Fin 6`.

The `Fin` models are noncanonical finite enumerations supplied by
`Fintype.equivFin`; the squarefree rank-two Boolean model remains canonical,
with least-first and greatest-first endpoint labels.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Transport the canonical finite enumeration across a proved cardinality. -/
noncomputable def fintypeEquivFinOfCard
    {α : Type*} [Fintype α] (k : ℕ)
    (hCard : Fintype.card α = k) : α ≃ Fin k :=
  (Fintype.equivFin α).trans (finCongr hCard)

/-- Ordinary rank-one paths form a one-point finite type. -/
noncomputable def rankOnePeelPathEquivFinOne
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 1) :
    PeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1 <| by
    rw [peelPath_card_eq_count]
    exact primeFactorPermutationCount_eq_one_of_prime
      (prime_of_omega_eq_one hn hOmega)

/-- Strict rank-one path certificates form a one-point finite type. -/
noncomputable def rankOneWellFoundedPeelPathEquivFinOne
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 1) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1 <| by
    rw [wellFoundedPeelPath_card_eq_count]
    exact primeFactorPermutationCount_eq_one_of_prime
      (prime_of_omega_eq_one hn hOmega)

/-- The rank-two prime-power ordinary path space is one point. -/
noncomputable def rankTwoPrimePowerPeelPathEquivFinOne
    (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    PeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1
    (primePower_peelPath_card_eq_one n hPrimePower)

/-- The rank-two prime-power strict path space is one point. -/
noncomputable def rankTwoPrimePowerWellFoundedEquivFinOne
    (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1
    (primePower_wellFoundedPeelPath_card_eq_one n hPrimePower)

/-- The rank-three prime-power ordinary path space is one point. -/
noncomputable def rankThreePrimePowerPeelPathEquivFinOne
    (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    PeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1
    (primePower_peelPath_card_eq_one n hPrimePower)

/-- The rank-three prime-power strict path space is one point. -/
noncomputable def rankThreePrimePowerWellFoundedEquivFinOne
    (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    WellFoundedPeelPath n ≃ Fin 1 :=
  fintypeEquivFinOfCard 1
    (primePower_wellFoundedPeelPath_card_eq_one n hPrimePower)

/-- The mixed rank-three ordinary path space has the exact model `Fin 3`. -/
noncomputable def rankThreeMixedPeelPathEquivFinThree
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    PeelPath n ≃ Fin 3 :=
  fintypeEquivFinOfCard 3
    (rankThree_mixed_peelPath_card_eq_three n hn hOmega hMixed)

/-- The mixed rank-three strict path space has the exact model `Fin 3`. -/
noncomputable def rankThreeMixedWellFoundedEquivFinThree
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    WellFoundedPeelPath n ≃ Fin 3 :=
  fintypeEquivFinOfCard 3 <| by
    rw [wellFoundedPeelPath_card_eq_count]
    exact (rankThree_permutationCount_eq_three_iff_mixed
      hn hOmega).2 hMixed

/-- The squarefree rank-three ordinary path space has the exact model `Fin 6`. -/
noncomputable def rankThreeSquarefreePeelPathEquivFinSix
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    PeelPath n ≃ Fin 6 :=
  fintypeEquivFinOfCard 6
    (rankThree_squarefree_peelPath_card_eq_six
      n hn hOmega hSquarefree)

/-- The squarefree rank-three strict path space has the exact model `Fin 6`. -/
noncomputable def rankThreeSquarefreeWellFoundedEquivFinSix
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    WellFoundedPeelPath n ≃ Fin 6 :=
  fintypeEquivFinOfCard 6 <| by
    rw [wellFoundedPeelPath_card_eq_count]
    exact (rankThree_permutationCount_eq_six_iff_squarefree
      hn hOmega).2 hSquarefree

/-- Universal exact finite-model atlas through arithmetic rank three. -/
def UniversalLowRankFiniteModelTheory : Prop :=
  (∀ n : ℕ, 1 < n → Ω n = 1 →
    Nonempty (PeelPath n ≃ Fin 1) ∧
      Nonempty (WellFoundedPeelPath n ≃ Fin 1)) ∧
  (∀ n : ℕ, 1 < n → Ω n = 2 → IsPrimePow n →
    Nonempty (PeelPath n ≃ Fin 1) ∧
      Nonempty (WellFoundedPeelPath n ≃ Fin 1)) ∧
  (∀ n : ℕ, 1 < n → Ω n = 2 → Squarefree n →
    Nonempty (PeelPath n ≃ Bool) ∧
      Nonempty (WellFoundedPeelPath n ≃ Bool)) ∧
  (∀ n : ℕ, 1 < n → Ω n = 3 → IsPrimePow n →
    Nonempty (PeelPath n ≃ Fin 1) ∧
      Nonempty (WellFoundedPeelPath n ≃ Fin 1)) ∧
  (∀ n : ℕ, 1 < n → Ω n = 3 →
    (¬IsPrimePow n ∧ ¬Squarefree n) →
    Nonempty (PeelPath n ≃ Fin 3) ∧
      Nonempty (WellFoundedPeelPath n ≃ Fin 3)) ∧
  (∀ n : ℕ, 1 < n → Ω n = 3 → Squarefree n →
    Nonempty (PeelPath n ≃ Fin 6) ∧
      Nonempty (WellFoundedPeelPath n ≃ Fin 6))

/-- Zero-input exact low-rank finite-model root. -/
theorem MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_ROOT :
    UniversalLowRankFiniteModelTheory := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hOmega
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankOnePeelPathEquivFinOne n hn hOmega⟩,
      ⟨rankOneWellFoundedPeelPathEquivFinOne n hn hOmega⟩⟩
  · intro n hn hOmega hPrimePower
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankTwoPrimePowerPeelPathEquivFinOne n hPrimePower⟩,
      ⟨rankTwoPrimePowerWellFoundedEquivFinOne n hPrimePower⟩⟩
  · intro n hn hOmega hSquarefree
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree⟩,
      ⟨rankTwoSquarefreeWellFoundedEquivBool
        n hn hOmega hSquarefree⟩⟩
  · intro n hn hOmega hPrimePower
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankThreePrimePowerPeelPathEquivFinOne n hPrimePower⟩,
      ⟨rankThreePrimePowerWellFoundedEquivFinOne n hPrimePower⟩⟩
  · intro n hn hOmega hMixed
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankThreeMixedPeelPathEquivFinThree
      n hn hOmega hMixed⟩,
      ⟨rankThreeMixedWellFoundedEquivFinThree
        n hn hOmega hMixed⟩⟩
  · intro n hn hOmega hSquarefree
    letI : NeZero n := ⟨by omega⟩
    exact ⟨⟨rankThreeSquarefreePeelPathEquivFinSix
      n hn hOmega hSquarefree⟩,
      ⟨rankThreeSquarefreeWellFoundedEquivFinSix
        n hn hOmega hSquarefree⟩⟩

/-- Capstone adjoining the exact finite models to the rank-three orbit
classification. -/
structure MonsterLowRankFiniteModelTerminalPackage : Prop where
  rankThreeOrbitTerminal : MonsterRankThreeOrbitTerminalPackage
  finiteModels : UniversalLowRankFiniteModelTheory

/-- Strongest prepared unconditional low-rank finite-model root. -/
theorem MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_TERMINAL_ROOT :
    MonsterLowRankFiniteModelTerminalPackage where
  rankThreeOrbitTerminal := MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT
  finiteModels := MONSTER_THEOREM_LOW_RANK_FINITE_MODEL_ROOT

end Monster
end FactorExtrema
