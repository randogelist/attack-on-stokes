import OddZetaConditional.Zeta7EulerStructuralClosure

/-!
# Optional single-arithmetic-input research wrapper

The moment and variational constructions are supplied by proved source.
The only research axiom in this wrapper is the sufficient cofinal
adjacent-root denominator admission. This is not an unconditional
irrationality claim.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerStructuralClosure.Research

open Zeta7EulerAdjacent

axiom AX04_ADJACENT_ROOT_DENOMINATOR_ADMISSION : AdjacentAdmission

theorem ZETA7_EULER_ADJACENT_ARITHMETIC_CLOSURE : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION
    AX04_ADJACENT_ROOT_DENOMINATOR_ADMISSION

end AttackOnZeta.Zeta7EulerStructuralClosure.Research
