import FactorExtremaMonsterConcrete

/-!
# Minimal work check for the public factor-extrema Monster theorem

This target contains only the exact public theorem surface and its transitive
axiom readout. It excludes the generic receiver, canonical wrappers, terminal
package, and supplementary compatibility layers.

A native exit-zero result is a scoped work pass. Final certification, database
admission, binary publication, and A-Tier promotion remain separate.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace PublicRootWorkCheck

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

end PublicRootWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
