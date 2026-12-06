import OddZetaConditional.OddZetaArithmeticGRHPlus

/-!
# Work-check surface for Arithmetic Grand RH Plus

This file checks only the conditional target composition.  It does not
construct the analytic provider package, the finite extraction transfer, or
an inhabitant of any RH statement.

PREPARED_SOURCE: no worker assignment or native result is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.OddZetaArithmeticGRHPlusWorkCheck

open OddZetaArithmeticGRHPlus

example :
    ODD_ZETA_ARITHMETIC_RH_PLUS →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_ARITHMETIC_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL

example :
    ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL

#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.ODD_ZETA_ARITHMETIC_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.arithmeticGrandRHPlus_to_conjectureZetaOdd
#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_FINITE_ARITHMETIC
#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_GLOBAL_PLSI
#print axioms AttackOnZeta.OddZetaArithmeticGRHPlus.ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_AHVRPNT_EXHAUSTION

end AttackOnZeta.OddZetaArithmeticGRHPlusWorkCheck
