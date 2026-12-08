import FactorExtremaMonsterPathIsomorphism_uncompiled

/-!
# Exact support of the factor-extrema path spaces

The path/factorization equivalence makes the support of the path types
completely explicit.  An ordered prime factorization has positive product, so
it cannot represent zero.  Conversely, the canonical prime-factor list of any
nonzero natural number supplies an ordered factorization, an ordinary peel
path, and its unique strict well-founded certificate.

Thus all three types are inhabited exactly on the nonzero naturals.  In
particular, `n = 1` carries the empty factor path, while `n = 0` carries no path.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Canonical ordered prime factorization of a nonzero natural. -/
def canonicalOrderedPrimeFactorization {n : ℕ} (hn : n ≠ 0) :
    OrderedPrimeFactorization n where
  factors := Stripping.ascendingFactors n
  factorsPrime := by
    intro p hp
    exact Stripping.prime_of_mem_ascending hp
  factorsProd := Stripping.ascendingFactors_prod hn

/-- An ordered prime factorization cannot have source zero. -/
theorem OrderedPrimeFactorization.source_ne_zero {n : ℕ}
    (ordering : OrderedPrimeFactorization n) : n ≠ 0 := by
  intro hn
  have hpos : 0 < ordering.factors.prod :=
    primeList_prod_pos ordering.factors ordering.factorsPrime
  rw [ordering.factorsProd, hn] at hpos
  exact (Nat.lt_irrefl 0) hpos

/-- Ordered prime factorizations exist exactly for nonzero naturals. -/
theorem ORDERED_PRIME_FACTORIZATION_NONEMPTY_IFF_NE_ZERO (n : ℕ) :
    Nonempty (OrderedPrimeFactorization n) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨ordering⟩
    exact ordering.source_ne_zero
  · intro hn
    exact ⟨canonicalOrderedPrimeFactorization hn⟩

/-- An ordinary peel path cannot have source zero. -/
theorem PeelPath.source_ne_zero {n : ℕ} (path : PeelPath n) : n ≠ 0 :=
  path.toOrderedPrimeFactorization.source_ne_zero

/-- Ordinary peel paths exist exactly for nonzero naturals. -/
theorem PEEL_PATH_NONEMPTY_IFF_NE_ZERO (n : ℕ) :
    Nonempty (PeelPath n) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨path⟩
    exact path.source_ne_zero
  · intro hn
    exact ⟨(canonicalOrderedPrimeFactorization hn).toPeelPath⟩

/-- A strict well-founded peel path cannot have source zero. -/
theorem WellFoundedPeelPath.source_ne_zero {n : ℕ}
    (path : WellFoundedPeelPath n) : n ≠ 0 :=
  path.toOrderedPrimeFactorization.source_ne_zero

/-- Strict well-founded peel paths exist exactly for nonzero naturals. -/
theorem WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO (n : ℕ) :
    Nonempty (WellFoundedPeelPath n) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨path⟩
    exact path.source_ne_zero
  · intro hn
    exact ⟨(canonicalOrderedPrimeFactorization hn).toWellFoundedPeelPath⟩

/-- The three equivalent path/factorization spaces have identical support. -/
theorem PATH_SPACE_SUPPORT_TRIPLE (n : ℕ) :
    (Nonempty (PeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (WellFoundedPeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (OrderedPrimeFactorization n) ↔ n ≠ 0) :=
  ⟨PEEL_PATH_NONEMPTY_IFF_NE_ZERO n,
    WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO n,
    ORDERED_PRIME_FACTORIZATION_NONEMPTY_IFF_NE_ZERO n⟩

/-- Zero supports no ordinary peel path. -/
theorem NO_PEEL_PATH_AT_ZERO : ¬Nonempty (PeelPath 0) := by
  rintro ⟨path⟩
  exact path.source_ne_zero rfl

/-- Zero supports no strict well-founded peel path. -/
theorem NO_WELL_FOUNDED_PEEL_PATH_AT_ZERO :
    ¬Nonempty (WellFoundedPeelPath 0) := by
  rintro ⟨path⟩
  exact path.source_ne_zero rfl

/-- One supports the canonical empty ordinary peel path. -/
theorem PEEL_PATH_AT_ONE : Nonempty (PeelPath 1) :=
  (PEEL_PATH_NONEMPTY_IFF_NE_ZERO 1).2 (by decide)

/-- One supports the canonical empty strict well-founded peel path. -/
theorem WELL_FOUNDED_PEEL_PATH_AT_ONE :
    Nonempty (WellFoundedPeelPath 1) :=
  (WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO 1).2 (by decide)

/-- Universal support classification. -/
def UniversalPathSpaceSupportTheory : Prop :=
  ∀ n : ℕ,
    (Nonempty (PeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (WellFoundedPeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (OrderedPrimeFactorization n) ↔ n ≠ 0)

/-- Zero-input universal support root. -/
theorem MONSTER_THEOREM_PATH_SPACE_SUPPORT_ROOT :
    UniversalPathSpaceSupportTheory := by
  intro n
  exact PATH_SPACE_SUPPORT_TRIPLE n

/-- Capstone adjoining exact support to the full path-isomorphism package. -/
structure MonsterPathSupportTerminalPackage : Prop where
  pathIsomorphismTerminal : MonsterPathIsomorphismTerminalPackage
  pathSupport : UniversalPathSpaceSupportTheory
  zeroOrdinaryEmpty : ¬Nonempty (PeelPath 0)
  zeroWellFoundedEmpty : ¬Nonempty (WellFoundedPeelPath 0)
  oneOrdinaryNonempty : Nonempty (PeelPath 1)
  oneWellFoundedNonempty : Nonempty (WellFoundedPeelPath 1)

/-- Strongest prepared zero-input root after adjoining exact support. -/
theorem MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT :
    MonsterPathSupportTerminalPackage where
  pathIsomorphismTerminal :=
    MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT
  pathSupport := MONSTER_THEOREM_PATH_SPACE_SUPPORT_ROOT
  zeroOrdinaryEmpty := NO_PEEL_PATH_AT_ZERO
  zeroWellFoundedEmpty := NO_WELL_FOUNDED_PEEL_PATH_AT_ZERO
  oneOrdinaryNonempty := PEEL_PATH_AT_ONE
  oneWellFoundedNonempty := WELL_FOUNDED_PEEL_PATH_AT_ONE

end Monster
end FactorExtrema
