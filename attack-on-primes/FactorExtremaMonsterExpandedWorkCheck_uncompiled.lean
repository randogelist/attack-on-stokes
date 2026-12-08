import FactorExtremaMonsterExpanded_uncompiled

/-!
# Uncompiled work check for the expanded Monster root

This target forces elaboration of the fully expanded theorem proposition, its
pointwise and universal roots, the exact equivalence with the concrete package,
and the expanded terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace ExpandedWorkCheck

example (n : ℕ) :
    ExpandedMonsterPackage n ↔ ConcreteMonsterPackage n :=
  EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE n

example {n : ℕ} (hn : 1 < n) :
    ExpandedMonsterPackage n :=
  MONSTER_THEOREM_EXPANDED hn

example : UniversalExpandedMonsterTheory :=
  MONSTER_THEOREM_EXPANDED_UNIVERSAL_ROOT

example :
    UniversalExpandedMonsterTheory ↔ UniversalConcreteMonsterTheory :=
  UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE

example : MonsterExpandedTerminalPackage :=
  MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT

example : UniversalConcreteMonsterTheory := by
  have h := MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT
  exact UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE.mp h.expanded

example : MonsterTerminalPackage := by
  have h := MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT
  exact h.terminal

end ExpandedWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.ExpandedMonsterPackage
#check @FactorExtrema.Monster.EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED
#check @FactorExtrema.Monster.UniversalExpandedMonsterTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE
#check @FactorExtrema.Monster.MonsterExpandedTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT
