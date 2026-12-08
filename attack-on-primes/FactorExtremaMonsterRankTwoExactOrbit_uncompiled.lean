import FactorExtremaMonsterRankTwoOrbit_uncompiled

/-!
# Exact two-point orbit model in the squarefree rank-two sector

The rank-two orbit layer proves that a squarefree rank-two natural has exactly
two ordinary peel paths and exactly two strict well-founded peel certificates.
It also proves that the canonical least-first and greatest-first endpoints are
distinct complete objects.

A finite type of cardinality two is exhausted by any two distinct elements.
Using this elementary finite-cardinality lemma, this module proves that every
path is exactly one of the two canonical endpoints and constructs explicit
Boolean equivalences

`PeelPath n ≃ Bool`

and

`WellFoundedPeelPath n ≃ Bool`,

with `false` representing the least-prime-first path and `true` representing
the greatest-prime-first path.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Any two distinct elements exhaust a finite type of cardinality two. -/
theorem eq_left_or_right_of_fintype_card_eq_two
    {α : Type*} [Fintype α]
    (hCard : Fintype.card α = 2)
    {left right value : α} (hNe : left ≠ right) :
    value = left ∨ value = right := by
  classical
  by_contra hNot
  have hValueLeft : value ≠ left := by
    intro hEq
    exact hNot (Or.inl hEq)
  have hValueRight : value ≠ right := by
    intro hEq
    exact hNot (Or.inr hEq)
  have hLeftValue : left ≠ value := hValueLeft.symm
  have hRightValue : right ≠ value := hValueRight.symm
  have hThree :
      ({left, right, value} : Finset α).card = 3 := by
    simp [hNe, hLeftValue, hRightValue]
  have hSubset :
      ({left, right, value} : Finset α) ⊆ Finset.univ := by
    intro x hx
    simp
  have hLe := Finset.card_le_card hSubset
  rw [hThree] at hLe
  simp [hCard] at hLe

/-- Every squarefree rank-two ordinary path is one of the two canonical
endpoints. -/
theorem rankTwo_squarefree_peelPath_eq_least_or_greatest
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n)
    (path : PeelPath n) :
    path = leastPeelPath hn ∨ path = greatestPeelPath hn := by
  exact eq_left_or_right_of_fintype_card_eq_two
    (rankTwo_squarefree_peelPath_card_eq_two
      n hn hOmega hSquarefree)
    (rankTwo_squarefree_leastPeelPath_ne_greatest
      hn hOmega hSquarefree)

/-- Every squarefree rank-two strict certificate is one of the two canonical
well-founded endpoints. -/
theorem rankTwo_squarefree_wellFounded_eq_least_or_greatest
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n)
    (path : WellFoundedPeelPath n) :
    path = leastWellFoundedPeelPath hn ∨
      path = greatestWellFoundedPeelPath hn := by
  exact eq_left_or_right_of_fintype_card_eq_two
    (rankTwo_squarefree_wellFoundedPeelPath_card_eq_two
      n hn hOmega hSquarefree)
    (rankTwo_squarefree_leastWellFounded_ne_greatest
      hn hOmega hSquarefree)

/-- Explicit Boolean model of the ordinary squarefree rank-two path space.
`false` is the least-first endpoint and `true` is the greatest-first endpoint. -/
noncomputable def rankTwoSquarefreePeelPathEquivBool
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    PeelPath n ≃ Bool := by
  classical
  let least : PeelPath n := leastPeelPath hn
  let greatest : PeelPath n := greatestPeelPath hn
  have hNe : least ≠ greatest := by
    simpa [least, greatest] using
      (rankTwo_squarefree_leastPeelPath_ne_greatest
        hn hOmega hSquarefree)
  refine {
    toFun := fun path => if path = least then false else true
    invFun := fun b => match b with
      | false => least
      | true => greatest
    left_inv := ?_
    right_inv := ?_
  }
  · intro path
    rcases rankTwo_squarefree_peelPath_eq_least_or_greatest
        n hn hOmega hSquarefree path with hLeast | hGreatest
    · subst path
      simp
    · subst path
      simp [hNe.symm]
  · intro b
    cases b <;> simp [hNe.symm]

/-- Explicit Boolean model of the strict well-founded squarefree rank-two path
space, with the same endpoint convention. -/
noncomputable def rankTwoSquarefreeWellFoundedEquivBool
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    WellFoundedPeelPath n ≃ Bool := by
  classical
  let least : WellFoundedPeelPath n := leastWellFoundedPeelPath hn
  let greatest : WellFoundedPeelPath n :=
    greatestWellFoundedPeelPath hn
  have hNe : least ≠ greatest := by
    simpa [least, greatest] using
      (rankTwo_squarefree_leastWellFounded_ne_greatest
        hn hOmega hSquarefree)
  refine {
    toFun := fun path => if path = least then false else true
    invFun := fun b => match b with
      | false => least
      | true => greatest
    left_inv := ?_
    right_inv := ?_
  }
  · intro path
    rcases rankTwo_squarefree_wellFounded_eq_least_or_greatest
        n hn hOmega hSquarefree path with hLeast | hGreatest
    · subst path
      simp
    · subst path
      simp [hNe.symm]
  · intro b
    cases b <;> simp [hNe.symm]

/-- The ordinary least endpoint has Boolean coordinate `false`. -/
@[simp] theorem rankTwoSquarefreePeelPathEquivBool_least
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree (leastPeelPath hn) = false := by
  simp [rankTwoSquarefreePeelPathEquivBool]

/-- The ordinary greatest endpoint has Boolean coordinate `true`. -/
@[simp] theorem rankTwoSquarefreePeelPathEquivBool_greatest
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree (greatestPeelPath hn) = true := by
  simp [rankTwoSquarefreePeelPathEquivBool,
    (rankTwo_squarefree_leastPeelPath_ne_greatest
      hn hOmega hSquarefree).symm]

/-- The strict least endpoint has Boolean coordinate `false`. -/
@[simp] theorem rankTwoSquarefreeWellFoundedEquivBool_least
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreeWellFoundedEquivBool
      n hn hOmega hSquarefree
        (leastWellFoundedPeelPath hn) = false := by
  simp [rankTwoSquarefreeWellFoundedEquivBool]

/-- The strict greatest endpoint has Boolean coordinate `true`. -/
@[simp] theorem rankTwoSquarefreeWellFoundedEquivBool_greatest
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    rankTwoSquarefreeWellFoundedEquivBool
      n hn hOmega hSquarefree
        (greatestWellFoundedPeelPath hn) = true := by
  simp [rankTwoSquarefreeWellFoundedEquivBool,
    (rankTwo_squarefree_leastWellFounded_ne_greatest
      hn hOmega hSquarefree).symm]

/-- Universal exact two-point orbit theory in the squarefree rank-two sector. -/
def UniversalRankTwoExactOrbitTheory : Prop :=
  ∀ n : ℕ, 1 < n → Ω n = 2 → Squarefree n →
    Nonempty (PeelPath n ≃ Bool) ∧
      Nonempty (WellFoundedPeelPath n ≃ Bool) ∧
      (∀ path : PeelPath n,
        path = leastPeelPath ‹1 < n› ∨
          path = greatestPeelPath ‹1 < n›) ∧
      (∀ path : WellFoundedPeelPath n,
        path = leastWellFoundedPeelPath ‹1 < n› ∨
          path = greatestWellFoundedPeelPath ‹1 < n›)

/-- Zero-input exact two-point orbit root. -/
theorem MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_ROOT :
    UniversalRankTwoExactOrbitTheory := by
  intro n hn hOmega hSquarefree
  letI : NeZero n := ⟨by omega⟩
  exact ⟨
    ⟨rankTwoSquarefreePeelPathEquivBool
      n hn hOmega hSquarefree⟩,
    ⟨rankTwoSquarefreeWellFoundedEquivBool
      n hn hOmega hSquarefree⟩,
    fun path =>
      rankTwo_squarefree_peelPath_eq_least_or_greatest
        n hn hOmega hSquarefree path,
    fun path =>
      rankTwo_squarefree_wellFounded_eq_least_or_greatest
        n hn hOmega hSquarefree path⟩

/-- Capstone adjoining the exact Boolean orbit model to the rank-two
classification package. -/
structure MonsterRankTwoExactOrbitTerminalPackage : Prop where
  rankTwoOrbitTerminal : MonsterRankTwoOrbitTerminalPackage
  exactTwoPointOrbit : UniversalRankTwoExactOrbitTheory

/-- Strongest prepared unconditional rank-two exact-orbit root. -/
theorem MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT :
    MonsterRankTwoExactOrbitTerminalPackage where
  rankTwoOrbitTerminal := MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT
  exactTwoPointOrbit := MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_ROOT

end Monster
end FactorExtrema
