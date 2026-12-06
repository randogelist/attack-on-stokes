import OddZetaConditional.RHToOddZetaFiniteArithmetic

/-!
# Work-check surface for the RH-to-odd-zeta finite-arithmetic reduction

The examples keep both the literal Riemann analytic providers and the one
finite extraction package explicit.  A future native work check validates
only this conditional reduction and its axiom dependencies; it does not
construct either package or prove the extraction conjecture.

PREPARED_SOURCE: no worker was assigned for this revision, and no native
execution is claimed.
-/

set_option autoImplicit false

namespace AttackOnZeta.RHToOddZetaFiniteArithmeticWorkCheck

open RHToOddZetaFiniteArithmetic

example
    (P : RiemannPrimeLaguerreProviders)
    (E : RiemannPrimeLaguerreCanonicalExtraction) :
    _root_.RiemannHypothesis → CONJECTURE_ZETA_ODD :=
  RH_TO_CONJECTURE_ZETA_ODD_OF_PRIME_LAGUERRE_EXTRACTION P E

example
    (P : RiemannPrimeLaguerreProviders)
    (E : RiemannPrimeLaguerreCanonicalExtraction) :
    _root_.RiemannHypothesis →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_PRIME_LAGUERRE_EXTRACTION P E

#print axioms AttackOnZeta.RHToOddZetaFiniteArithmetic.ALL_SLOPE_QQRH_OF_RH
#print axioms AttackOnZeta.RHToOddZetaFiniteArithmetic.ALL_CANONICAL_ZERO_INTEGER_CONES_OF_RH
#print axioms AttackOnZeta.RHToOddZetaFiniteArithmetic.RIEMANN_FINITE_PRIME_LAGUERRE_BOUND_OF_RH
#print axioms AttackOnZeta.RHToOddZetaFiniteArithmetic.RH_TO_CONJECTURE_ZETA_ODD_OF_PRIME_LAGUERRE_EXTRACTION
#print axioms AttackOnZeta.RHToOddZetaFiniteArithmetic.RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_PRIME_LAGUERRE_EXTRACTION

end AttackOnZeta.RHToOddZetaFiniteArithmeticWorkCheck
