import MonsterTheorem

/-!
# Direct work check for the concrete MONSTER_THEOREM

This module checks the actual polynomial and arithmetic-circuit lower-bound
root in `MonsterTheorem.lean`.  It is separate from the generic
`FactorExtrema.Monster` conditional receiver.

The re-export declarations force elaboration of the exact root, circuit
transfer, and sharpness statements.  The terminal commands expose the axiom
surface of the direct dependency chain.

A native work pass for this module is evidence for the concrete theorem source,
not final certification, database admission, or publication.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace WorkCheck

/-- Exact re-export of the concrete polynomial conversion lower bound. -/
theorem root_reexport {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree :=
  MONSTER_THEOREM h3 hr hrp F hF hmap

/-- Exact re-export of the multiplication-depth lower bound. -/
theorem circuit_reexport {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p)))
    (hF : 0 < c.polynomial.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    p - r ≤ c.mulDepth :=
  MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap

/-- Exact re-export of sharpness: every universal converter has depth at least
`p-r`, and the repeated-squaring iterate attains that depth. -/
theorem sharp_reexport {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (∀ c : Circuit (ZMod (mersenne p)),
      0 < c.polynomial.natDegree →
      (∀ x : ZMod (mersenne p),
        traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) →
      p - r ≤ c.mulDepth) ∧
    (∃ c : Circuit (ZMod (mersenne p)),
      c.mulDepth = p - r ∧
      0 < c.polynomial.natDegree ∧
      ∀ x : ZMod (mersenne p),
        traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) :=
  MONSTER_THEOREM_SHARP h3 hr hrp

end WorkCheck
end MonsterTheorem

#check @MonsterTheorem.seedSet_card_of_torus
#check @MonsterTheorem.mersenne_seedSet_card
#check @MonsterTheorem.degree_lower_of_full_fibre
#check @MonsterTheorem.MONSTER_THEOREM
#check @MonsterTheorem.Circuit.degree_le
#check @MonsterTheorem.MONSTER_THEOREM_CIRCUIT
#check @MonsterTheorem.MONSTER_THEOREM_SHARP
#check @MonsterTheorem.MONSTER_THEOREM_TOTAL_DEPTH
#check @MonsterTheorem.MONSTER_THEOREM_PARTIAL_CIRCUIT
#check @MonsterTheorem.WorkCheck.root_reexport
#check @MonsterTheorem.WorkCheck.circuit_reexport
#check @MonsterTheorem.WorkCheck.sharp_reexport

#print axioms MonsterTheorem.seedSet_card_of_torus
#print axioms MonsterTheorem.mersenne_seedSet_card
#print axioms MonsterTheorem.degree_lower_of_full_fibre
#print axioms MonsterTheorem.Circuit.degree_le
#print axioms MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM_CIRCUIT
#print axioms MonsterTheorem.MONSTER_THEOREM_SHARP
#print axioms MonsterTheorem.WorkCheck.root_reexport
#print axioms MonsterTheorem.WorkCheck.circuit_reexport
#print axioms MonsterTheorem.WorkCheck.sharp_reexport
