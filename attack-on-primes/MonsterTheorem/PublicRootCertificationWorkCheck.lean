import MonsterTheorem.Core

/-!
# Certification readout for MONSTER_THEOREM

This fresh module is the decisive native readout surface for
`MonsterTheorem.MONSTER_THEOREM`.  It imports only the three-stage theorem core,
forces one arbitrary application, and emits one declaration readout plus one
transitive axiom readout.

The distinct module name prevents an older cached work-check artifact from
substituting for the requested compiler transcript.  Native exit zero remains a
work pass, not final certification, database admission, binary publication, or
A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace PublicRootCertificationWorkCheck

example {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree :=
  MONSTER_THEOREM h3 hr hrp F hF hmap

end PublicRootCertificationWorkCheck
end MonsterTheorem

#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
