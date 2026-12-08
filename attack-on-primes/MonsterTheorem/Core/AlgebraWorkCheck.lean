import MonsterTheorem.Core.Algebra

/-!
# Work check for the algebraic MONSTER_THEOREM layer

This module isolates trace iteration, polynomial degree growth, seed-set root
counting, and the reciprocal-pair formula. Native success is a scoped work pass,
not final certification or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace CoreAlgebraWorkCheck

example {K : Type*} [Field K] (k : ℕ) :
    (traceIter (X : K[X]) k).natDegree = 2 ^ k :=
  degree_seedPolynomial k

example {K : Type*} [Field K] (k : ℕ) :
    (seedSet K k).card ≤ 2 ^ k :=
  seedSet_card_upper k

example {K : Type*} [Field K] {u v : K}
    (huv : u * v = 1) (k : ℕ) :
    traceIter (u + v) k = u ^ (2 ^ k) + v ^ (2 ^ k) :=
  traceIter_pair huv k

end CoreAlgebraWorkCheck
end MonsterTheorem

#check @MonsterTheorem.traceIter
#check @MonsterTheorem.traceIter_add
#check @MonsterTheorem.map_traceIter
#check @MonsterTheorem.eval_traceIter
#check @MonsterTheorem.degree_traceIter
#check @MonsterTheorem.degree_seedPolynomial
#check @MonsterTheorem.seedSet
#check @MonsterTheorem.mem_seedSet
#check @MonsterTheorem.card_successful_inputs_le
#check @MonsterTheorem.seedSet_card_upper
#check @MonsterTheorem.traceIter_pair

#print axioms MonsterTheorem.degree_traceIter
#print axioms MonsterTheorem.degree_seedPolynomial
#print axioms MonsterTheorem.mem_seedSet
#print axioms MonsterTheorem.card_successful_inputs_le
#print axioms MonsterTheorem.seedSet_card_upper
#print axioms MonsterTheorem.traceIter_pair
