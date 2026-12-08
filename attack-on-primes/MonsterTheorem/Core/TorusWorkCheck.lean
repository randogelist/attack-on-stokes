import MonsterTheorem.Core.Torus

/-!
# Work check for the finite-field torus MONSTER_THEOREM layer

This module isolates the exact seed-cardinality construction and its Mersenne
specialization. Native success is a scoped work pass, not final certification or
A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace MonsterTheorem
namespace CoreTorusWorkCheck

example {q k : ℕ} [Fact q.Prime]
    (hq_gt : 2 < q) (hdvd : 2 ^ (k + 2) ∣ q + 1) :
    (seedSet (ZMod q) k).card = 2 ^ k :=
  seedSet_card_of_torus hq_gt hdvd

example {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (seedSet (ZMod (mersenne p)) (r - 2)).card = 2 ^ (r - 2) :=
  mersenne_seedSet_card h3 hr hrp

end CoreTorusWorkCheck
end MonsterTheorem

#check @MonsterTheorem.seedSet_card_of_torus
#check @MonsterTheorem.mersenne_seedSet_card

#print axioms MonsterTheorem.seedSet_card_of_torus
#print axioms MonsterTheorem.mersenne_seedSet_card
