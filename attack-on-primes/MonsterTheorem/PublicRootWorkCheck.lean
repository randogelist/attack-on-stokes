import MonsterTheorem.Core

/-!
# Minimal work check for the original MONSTER_THEOREM

This target checks the sharp positive-degree polynomial seed-conversion lower
bound in namespace `MonsterTheorem`. It imports only the exact theorem core,
not the later circuit, straight-line, optimality, or aggregate A-Tier layers.

The module forces one arbitrary application of the exact theorem, then requests
its declaration and transitive axiom readout. A native exit-zero result remains
a scoped work pass, not final certification or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace PublicRootWorkCheck

example {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree :=
  MONSTER_THEOREM h3 hr hrp F hF hmap

end PublicRootWorkCheck
end MonsterTheorem

#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
