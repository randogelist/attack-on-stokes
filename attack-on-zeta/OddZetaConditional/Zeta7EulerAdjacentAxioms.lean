import OddZetaConditional.Zeta7EulerAdjacent

/-!
# Optional two-input research wrapper for the adjacent-root route

The actual Euler positive moment model is constructed in the imported
source. This wrapper admits only the remaining variational bridge and
the distinct sufficient adjacent-root arithmetic admission.
Its premise-free surface conclusion is conditional on these two axioms.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerAdjacent.Research

open Zeta7EulerHankel

axiom AX02_EULER_HANKEL_VARIATIONAL : MomentToDeterminantBridge

axiom AX04_ADJACENT_ROOT_DENOMINATOR_ADMISSION : AdjacentAdmission

theorem ZETA7_EULER_ADJACENT_CONDITIONAL_FORMAL_CLOSURE :
    Irrational (oddZeta 3) :=
  ZETA7_EULER_ADJACENT_CONDITIONAL_IRRATIONALITY
    AX02_EULER_HANKEL_VARIATIONAL
    AX04_ADJACENT_ROOT_DENOMINATOR_ADMISSION

end AttackOnZeta.Zeta7EulerAdjacent.Research
