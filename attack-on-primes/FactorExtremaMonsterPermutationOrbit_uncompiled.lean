import FactorExtremaMonsterPathSupport_uncompiled

/-!
# Peel paths as the exact permutation orbit of the canonical factor list

For a nonzero natural `n`, an ordered prime factorization is precisely a list in
the permutation orbit of `Stripping.ascendingFactors n`.  Composing this
identification with the previously prepared path equivalences gives exact
isomorphisms

`PeelPath n ≃ PrimeFactorPermutationOrbit n`

and

`WellFoundedPeelPath n ≃ PrimeFactorPermutationOrbit n`.

This upgrades the all-path permutation theorem from a field of a certificate to
a complete type classification.  The filename is deliberately marked
`_uncompiled`; no native Lean or Lake execution is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- The literal permutation orbit of the canonical ascending prime-factor
list. -/
def PrimeFactorPermutationOrbit (n : ℕ) :=
  { factors : List ℕ //
    List.Perm factors (Stripping.ascendingFactors n) }

namespace OrderedPrimeFactorization

/-- Forget the product/prime proof fields and retain the exact permutation-orbit
point. -/
def toPermutationOrbit {n : ℕ}
    (ordering : OrderedPrimeFactorization n) :
    PrimeFactorPermutationOrbit n :=
  ⟨ordering.factors,
    primeFactorList_perm_ascending
      ordering.factorsProd ordering.factorsPrime⟩

end OrderedPrimeFactorization

namespace PrimeFactorPermutationOrbit

/-- Recover the ordered prime factorization from a permutation-orbit point. -/
def toOrderedPrimeFactorization {n : ℕ} (hn : n ≠ 0)
    (orbit : PrimeFactorPermutationOrbit n) :
    OrderedPrimeFactorization n where
  factors := orbit.1
  factorsPrime := by
    intro p hp
    apply Stripping.prime_of_mem_ascending
    exact (List.Perm.mem_iff orbit.2).mp hp
  factorsProd := by
    calc
      orbit.1.prod = (Stripping.ascendingFactors n).prod :=
        orbit.2.prod_eq
      _ = n := Stripping.ascendingFactors_prod hn

end PrimeFactorPermutationOrbit

/-- Ordered factorization is recovered exactly from its orbit point. -/
@[simp] theorem orderedPrimeFactorization_permutationOrbit_roundTrip
    {n : ℕ} (hn : n ≠ 0)
    (ordering : OrderedPrimeFactorization n) :
    ordering.toPermutationOrbit.toOrderedPrimeFactorization hn = ordering := by
  cases ordering
  rfl

/-- A permutation-orbit point is recovered exactly from its ordered
factorization. -/
@[simp] theorem permutationOrbit_orderedPrimeFactorization_roundTrip
    {n : ℕ} (hn : n ≠ 0)
    (orbit : PrimeFactorPermutationOrbit n) :
    (orbit.toOrderedPrimeFactorization hn).toPermutationOrbit = orbit := by
  apply Subtype.ext
  rfl

/-- Exact equivalence between ordered prime factorizations and the canonical
permutation orbit. -/
def orderedPrimeFactorizationPermutationOrbitEquiv
    (n : ℕ) (hn : n ≠ 0) :
    OrderedPrimeFactorization n ≃ PrimeFactorPermutationOrbit n where
  toFun := OrderedPrimeFactorization.toPermutationOrbit
  invFun := PrimeFactorPermutationOrbit.toOrderedPrimeFactorization hn
  left_inv := orderedPrimeFactorization_permutationOrbit_roundTrip hn
  right_inv := permutationOrbit_orderedPrimeFactorization_roundTrip hn

/-- Exact equivalence between ordinary peel paths and the canonical prime-factor
permutation orbit. -/
def peelPathPermutationOrbitEquiv (n : ℕ) (hn : n ≠ 0) :
    PeelPath n ≃ PrimeFactorPermutationOrbit n :=
  (peelPathOrderedPrimeFactorizationEquiv n).trans
    (orderedPrimeFactorizationPermutationOrbitEquiv n hn)

/-- Exact equivalence between strict well-founded paths and the same canonical
permutation orbit. -/
def wellFoundedPeelPathPermutationOrbitEquiv
    (n : ℕ) (hn : n ≠ 0) :
    WellFoundedPeelPath n ≃ PrimeFactorPermutationOrbit n :=
  (wellFoundedPeelPathOrderedPrimeFactorizationEquiv n).trans
    (orderedPrimeFactorizationPermutationOrbitEquiv n hn)

/-- Canonical ascending point of the permutation orbit. -/
def ascendingPermutationOrbit (n : ℕ) :
    PrimeFactorPermutationOrbit n :=
  ⟨Stripping.ascendingFactors n, List.Perm.refl _⟩

/-- Canonical descending point of the permutation orbit. -/
def descendingPermutationOrbit (n : ℕ) :
    PrimeFactorPermutationOrbit n :=
  ⟨Stripping.descendingFactors n,
    Stripping.descendingFactors_perm_ascending n⟩

/-- The canonical least-prime path maps to the ascending orbit endpoint. -/
@[simp] theorem leastPeelPath_toPermutationOrbit {n : ℕ}
    (hn : 1 < n) :
    peelPathPermutationOrbitEquiv n (by omega) (leastPeelPath hn) =
      ascendingPermutationOrbit n := by
  apply Subtype.ext
  rfl

/-- The canonical greatest-prime path maps to the descending orbit endpoint. -/
@[simp] theorem greatestPeelPath_toPermutationOrbit {n : ℕ}
    (hn : 1 < n) :
    peelPathPermutationOrbitEquiv n (by omega) (greatestPeelPath hn) =
      descendingPermutationOrbit n := by
  apply Subtype.ext
  rfl

/-- Universal nonzero permutation-orbit classification. -/
def UniversalPermutationOrbitIsomorphismTheory : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    Nonempty (OrderedPrimeFactorization n ≃
      PrimeFactorPermutationOrbit n) ∧
    Nonempty (PeelPath n ≃ PrimeFactorPermutationOrbit n) ∧
    Nonempty (WellFoundedPeelPath n ≃
      PrimeFactorPermutationOrbit n)

/-- Zero-input root for the exact permutation-orbit classification. -/
theorem MONSTER_THEOREM_PERMUTATION_ORBIT_ISOMORPHISM_ROOT :
    UniversalPermutationOrbitIsomorphismTheory := by
  intro n hn
  exact ⟨⟨orderedPrimeFactorizationPermutationOrbitEquiv n hn⟩,
    ⟨peelPathPermutationOrbitEquiv n hn⟩,
    ⟨wellFoundedPeelPathPermutationOrbitEquiv n hn⟩⟩

/-- Capstone adjoining the literal permutation-orbit classification. -/
structure MonsterPermutationOrbitTerminalPackage : Prop where
  pathSupportTerminal : MonsterPathSupportTerminalPackage
  permutationOrbitIsomorphism :
    UniversalPermutationOrbitIsomorphismTheory

/-- Strongest prepared zero-input root after adjoining the permutation orbit. -/
theorem MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT :
    MonsterPermutationOrbitTerminalPackage where
  pathSupportTerminal := MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT
  permutationOrbitIsomorphism :=
    MONSTER_THEOREM_PERMUTATION_ORBIT_ISOMORPHISM_ROOT

end Monster
end FactorExtrema
