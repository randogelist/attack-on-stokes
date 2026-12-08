import FactorExtremaMonsterPathSupport_uncompiled

/-!
# Uncompiled work check for exact path-space support

This target forces elaboration of the canonical nonzero factorization, the
three nonemptiness classifications, the zero/one endpoint statements, the
universal support root, and the terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace PathSupportWorkCheck

example {n : ℕ} (hn : n ≠ 0) : OrderedPrimeFactorization n :=
  canonicalOrderedPrimeFactorization hn

example {n : ℕ} (ordering : OrderedPrimeFactorization n) : n ≠ 0 :=
  ordering.source_ne_zero

example (n : ℕ) :
    Nonempty (OrderedPrimeFactorization n) ↔ n ≠ 0 :=
  ORDERED_PRIME_FACTORIZATION_NONEMPTY_IFF_NE_ZERO n

example (n : ℕ) : Nonempty (PeelPath n) ↔ n ≠ 0 :=
  PEEL_PATH_NONEMPTY_IFF_NE_ZERO n

example (n : ℕ) : Nonempty (WellFoundedPeelPath n) ↔ n ≠ 0 :=
  WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO n

example (n : ℕ) :
    (Nonempty (PeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (WellFoundedPeelPath n) ↔ n ≠ 0) ∧
    (Nonempty (OrderedPrimeFactorization n) ↔ n ≠ 0) :=
  PATH_SPACE_SUPPORT_TRIPLE n

example : ¬Nonempty (PeelPath 0) :=
  NO_PEEL_PATH_AT_ZERO

example : ¬Nonempty (WellFoundedPeelPath 0) :=
  NO_WELL_FOUNDED_PEEL_PATH_AT_ZERO

example : Nonempty (PeelPath 1) :=
  PEEL_PATH_AT_ONE

example : Nonempty (WellFoundedPeelPath 1) :=
  WELL_FOUNDED_PEEL_PATH_AT_ONE

example : UniversalPathSpaceSupportTheory :=
  MONSTER_THEOREM_PATH_SPACE_SUPPORT_ROOT

example : MonsterPathSupportTerminalPackage :=
  MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT

example : MonsterPathIsomorphismTerminalPackage := by
  have h := MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT
  exact h.pathIsomorphismTerminal

end PathSupportWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.canonicalOrderedPrimeFactorization
#check @FactorExtrema.Monster.OrderedPrimeFactorization.source_ne_zero
#check @FactorExtrema.Monster.ORDERED_PRIME_FACTORIZATION_NONEMPTY_IFF_NE_ZERO
#check @FactorExtrema.Monster.PeelPath.source_ne_zero
#check @FactorExtrema.Monster.PEEL_PATH_NONEMPTY_IFF_NE_ZERO
#check @FactorExtrema.Monster.WellFoundedPeelPath.source_ne_zero
#check @FactorExtrema.Monster.WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO
#check @FactorExtrema.Monster.PATH_SPACE_SUPPORT_TRIPLE
#check @FactorExtrema.Monster.NO_PEEL_PATH_AT_ZERO
#check @FactorExtrema.Monster.NO_WELL_FOUNDED_PEEL_PATH_AT_ZERO
#check @FactorExtrema.Monster.PEEL_PATH_AT_ONE
#check @FactorExtrema.Monster.WELL_FOUNDED_PEEL_PATH_AT_ONE
#check @FactorExtrema.Monster.UniversalPathSpaceSupportTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_PATH_SPACE_SUPPORT_ROOT
#check @FactorExtrema.Monster.MonsterPathSupportTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.canonicalOrderedPrimeFactorization
#print axioms FactorExtrema.Monster.OrderedPrimeFactorization.source_ne_zero
#print axioms FactorExtrema.Monster.ORDERED_PRIME_FACTORIZATION_NONEMPTY_IFF_NE_ZERO
#print axioms FactorExtrema.Monster.PEEL_PATH_NONEMPTY_IFF_NE_ZERO
#print axioms FactorExtrema.Monster.WELL_FOUNDED_PEEL_PATH_NONEMPTY_IFF_NE_ZERO
#print axioms FactorExtrema.Monster.PATH_SPACE_SUPPORT_TRIPLE
#print axioms FactorExtrema.Monster.NO_PEEL_PATH_AT_ZERO
#print axioms FactorExtrema.Monster.NO_WELL_FOUNDED_PEEL_PATH_AT_ZERO
#print axioms FactorExtrema.Monster.PEEL_PATH_AT_ONE
#print axioms FactorExtrema.Monster.WELL_FOUNDED_PEEL_PATH_AT_ONE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PATH_SPACE_SUPPORT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PATH_SUPPORT_TERMINAL_ROOT
