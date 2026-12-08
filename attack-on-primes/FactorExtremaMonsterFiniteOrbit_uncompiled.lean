import FactorExtremaMonsterPermutationOrbit_uncompiled
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Permutation

/-!
# Finite enumeration and cardinality of factor-extrema path spaces

The literal permutation orbit can be represented by the deduplicated finite
list of all permutations of `Stripping.ascendingFactors n`.  This module
prepares exact equivalences from the three path/factorization spaces to that
finite subtype, equips the spaces with finite enumerations for nonzero `n`, and
identifies their cardinality with the number of distinct factor orderings.

The elementary bound

`1 ≤ pathCount n ≤ Nat.factorial (Ω n)`

then follows from the canonical ordering and `List.length_permutations`.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Deduplicated finite enumeration of the canonical prime-factor permutation
orbit. -/
def primeFactorPermutationFinset (n : ℕ) : Finset (List ℕ) :=
  (Stripping.ascendingFactors n).permutations.toFinset

/-- Membership in the finite enumeration is exactly permutation-equivalence to
the canonical ascending factor list. -/
theorem mem_primeFactorPermutationFinset {n : ℕ} {factors : List ℕ} :
    factors ∈ primeFactorPermutationFinset n ↔
      List.Perm factors (Stripping.ascendingFactors n) := by
  simp [primeFactorPermutationFinset, List.mem_permutations]

/-- The finite subtype underlying the deduplicated enumeration. -/
def PrimeFactorPermutationFiniteOrbit (n : ℕ) :=
  ↥(primeFactorPermutationFinset n)

/-- The concrete finite orbit carries the canonical subtype enumeration. -/
noncomputable instance primeFactorPermutationFiniteOrbitFintype (n : ℕ) :
    Fintype (PrimeFactorPermutationFiniteOrbit n) := by
  unfold PrimeFactorPermutationFiniteOrbit
  infer_instance

/-- The abstract permutation orbit and its concrete finite enumeration are
exactly equivalent. -/
def permutationOrbitFiniteEquiv (n : ℕ) :
    PrimeFactorPermutationOrbit n ≃
      PrimeFactorPermutationFiniteOrbit n where
  toFun := fun orbit =>
    ⟨orbit.1,
      (mem_primeFactorPermutationFinset).2 orbit.2⟩
  invFun := fun orbit =>
    ⟨orbit.1,
      (mem_primeFactorPermutationFinset).1 orbit.2⟩
  left_inv := by
    intro orbit
    apply Subtype.ext
    rfl
  right_inv := by
    intro orbit
    apply Subtype.ext
    rfl

/-- Number of distinct prime-factor orderings, with repetitions removed. -/
def primeFactorPermutationCount (n : ℕ) : ℕ :=
  (primeFactorPermutationFinset n).card

/-- The finite orbit has the expected cardinality. -/
theorem finitePermutationOrbit_card_eq_count (n : ℕ) :
    Fintype.card (PrimeFactorPermutationFiniteOrbit n) =
      primeFactorPermutationCount n := by
  change Fintype.card ↥(primeFactorPermutationFinset n) =
    (primeFactorPermutationFinset n).card
  exact Fintype.card_coe (primeFactorPermutationFinset n)

/-- Transport the finite enumeration to the abstract permutation orbit. -/
noncomputable instance primeFactorPermutationOrbitFintype (n : ℕ) :
    Fintype (PrimeFactorPermutationOrbit n) :=
  Fintype.ofEquiv (PrimeFactorPermutationFiniteOrbit n)
    (permutationOrbitFiniteEquiv n).symm

/-- Abstract orbit cardinality equals the distinct-ordering count. -/
theorem permutationOrbit_card_eq_count (n : ℕ) :
    Fintype.card (PrimeFactorPermutationOrbit n) =
      primeFactorPermutationCount n := by
  calc
    Fintype.card (PrimeFactorPermutationOrbit n) =
        Fintype.card (PrimeFactorPermutationFiniteOrbit n) :=
      Fintype.card_congr (permutationOrbitFiniteEquiv n)
    _ = primeFactorPermutationCount n :=
      finitePermutationOrbit_card_eq_count n

/-- Nonzero ordered prime factorizations inherit the finite orbit
enumeration. -/
noncomputable instance orderedPrimeFactorizationFintype
    (n : ℕ) [NeZero n] : Fintype (OrderedPrimeFactorization n) :=
  Fintype.ofEquiv (PrimeFactorPermutationOrbit n)
    (orderedPrimeFactorizationPermutationOrbitEquiv n
      (NeZero.ne n)).symm

/-- Nonzero ordinary peel paths inherit the finite orbit enumeration. -/
noncomputable instance peelPathFintype
    (n : ℕ) [NeZero n] : Fintype (PeelPath n) :=
  Fintype.ofEquiv (PrimeFactorPermutationOrbit n)
    (peelPathPermutationOrbitEquiv n (NeZero.ne n)).symm

/-- Nonzero strict well-founded paths inherit the finite orbit enumeration. -/
noncomputable instance wellFoundedPeelPathFintype
    (n : ℕ) [NeZero n] : Fintype (WellFoundedPeelPath n) :=
  Fintype.ofEquiv (PrimeFactorPermutationOrbit n)
    (wellFoundedPeelPathPermutationOrbitEquiv n
      (NeZero.ne n)).symm

/-- Ordered factorization cardinality equals the distinct-ordering count. -/
theorem orderedPrimeFactorization_card_eq_count
    (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) =
      primeFactorPermutationCount n := by
  calc
    Fintype.card (OrderedPrimeFactorization n) =
        Fintype.card (PrimeFactorPermutationOrbit n) :=
      Fintype.card_congr
        (orderedPrimeFactorizationPermutationOrbitEquiv n
          (NeZero.ne n))
    _ = primeFactorPermutationCount n :=
      permutationOrbit_card_eq_count n

/-- Ordinary path cardinality equals the distinct-ordering count. -/
theorem peelPath_card_eq_count (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) =
      primeFactorPermutationCount n := by
  calc
    Fintype.card (PeelPath n) =
        Fintype.card (PrimeFactorPermutationOrbit n) :=
      Fintype.card_congr
        (peelPathPermutationOrbitEquiv n (NeZero.ne n))
    _ = primeFactorPermutationCount n :=
      permutationOrbit_card_eq_count n

/-- Strict well-founded path cardinality equals the same distinct-ordering
count. -/
theorem wellFoundedPeelPath_card_eq_count
    (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) =
      primeFactorPermutationCount n := by
  calc
    Fintype.card (WellFoundedPeelPath n) =
        Fintype.card (PrimeFactorPermutationOrbit n) :=
      Fintype.card_congr
        (wellFoundedPeelPathPermutationOrbitEquiv n
          (NeZero.ne n))
    _ = primeFactorPermutationCount n :=
      permutationOrbit_card_eq_count n

/-- Exact finite equivalence for ordered prime factorizations. -/
def orderedPrimeFactorizationFiniteOrbitEquiv
    (n : ℕ) (hn : n ≠ 0) :
    OrderedPrimeFactorization n ≃
      PrimeFactorPermutationFiniteOrbit n :=
  (orderedPrimeFactorizationPermutationOrbitEquiv n hn).trans
    (permutationOrbitFiniteEquiv n)

/-- Exact finite equivalence for ordinary peel paths. -/
def peelPathFiniteOrbitEquiv (n : ℕ) (hn : n ≠ 0) :
    PeelPath n ≃ PrimeFactorPermutationFiniteOrbit n :=
  (peelPathPermutationOrbitEquiv n hn).trans
    (permutationOrbitFiniteEquiv n)

/-- Exact finite equivalence for strict well-founded paths. -/
def wellFoundedPeelPathFiniteOrbitEquiv
    (n : ℕ) (hn : n ≠ 0) :
    WellFoundedPeelPath n ≃
      PrimeFactorPermutationFiniteOrbit n :=
  (wellFoundedPeelPathPermutationOrbitEquiv n hn).trans
    (permutationOrbitFiniteEquiv n)

/-- At least the canonical ordering occurs. -/
theorem primeFactorPermutationCount_pos (n : ℕ) :
    0 < primeFactorPermutationCount n := by
  apply Finset.card_pos.mpr
  refine ⟨Stripping.ascendingFactors n, ?_⟩
  exact (mem_primeFactorPermutationFinset).2 (List.Perm.refl _)

/-- Deduplication can only decrease the factorial-sized permutation list. -/
theorem primeFactorPermutationCount_le_factorial (n : ℕ) :
    primeFactorPermutationCount n ≤ Nat.factorial (Ω n) := by
  calc
    primeFactorPermutationCount n =
        ((Stripping.ascendingFactors n).permutations.toFinset).card := rfl
    _ ≤ (Stripping.ascendingFactors n).permutations.length :=
      List.toFinset_card_le _
    _ = Nat.factorial ((Stripping.ascendingFactors n).length) :=
      List.length_permutations _
    _ = Nat.factorial (Ω n) := by
      rw [Stripping.ascendingFactors_length]

/-- Universal exact finite enumeration and factorial bound. -/
def UniversalFinitePathEnumerationTheory : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    Nonempty (OrderedPrimeFactorization n ≃
      PrimeFactorPermutationFiniteOrbit n) ∧
    Nonempty (PeelPath n ≃
      PrimeFactorPermutationFiniteOrbit n) ∧
    Nonempty (WellFoundedPeelPath n ≃
      PrimeFactorPermutationFiniteOrbit n) ∧
    0 < primeFactorPermutationCount n ∧
    primeFactorPermutationCount n ≤ Nat.factorial (Ω n)

/-- Zero-input root for finite path enumeration. -/
theorem MONSTER_THEOREM_FINITE_PATH_ENUMERATION_ROOT :
    UniversalFinitePathEnumerationTheory := by
  intro n hn
  exact ⟨⟨orderedPrimeFactorizationFiniteOrbitEquiv n hn⟩,
    ⟨peelPathFiniteOrbitEquiv n hn⟩,
    ⟨wellFoundedPeelPathFiniteOrbitEquiv n hn⟩,
    primeFactorPermutationCount_pos n,
    primeFactorPermutationCount_le_factorial n⟩

/-- Capstone adjoining finite enumeration and cardinality control. -/
structure MonsterFiniteOrbitTerminalPackage : Prop where
  permutationOrbitTerminal : MonsterPermutationOrbitTerminalPackage
  finiteEnumeration : UniversalFinitePathEnumerationTheory

/-- Strongest prepared zero-input root after adjoining finite enumeration. -/
theorem MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT :
    MonsterFiniteOrbitTerminalPackage where
  permutationOrbitTerminal :=
    MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT
  finiteEnumeration := MONSTER_THEOREM_FINITE_PATH_ENUMERATION_ROOT

end Monster
end FactorExtrema
