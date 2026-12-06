import OddZetaConditional.OddZetaEulerMomentConstruction
import OddZetaConditional.ConjectureZetaOdd

/-!
# Uniform structural closure for the fixed odd-zeta conjecture

The positive moment and finite-dimensional variational constructions supply
the actual canonical structural providers at every odd weight. The public
irrationality implication takes only CONJECTURE_ZETA_ODD. It introduces no
research axiom and has no caller-supplied structural-provider argument.

This source is prepared for the assigned native worker. Native work-check
and certification evidence must remain bound to its exact source revision.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.OddZetaUniformStructuralClosure

theorem ODD_ZETA_POSITIVE_ERRORS (k : ℕ) (hk : 1 ≤ k) :
    UniformAdjacentAdmission.PositiveErrors
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k) :=
  OddZetaEulerStructure.positiveErrors_of_gramProviders k
    (OddZetaEulerMomentConstruction.canonicalGramProviders k hk)

theorem ODD_ZETA_HALF_CONTRACTION (k : ℕ) (hk : 1 ≤ k) :
    UniformAdjacentAdmission.HalfContraction
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k) :=
  OddZetaEulerStructure.halfContraction_of_gramProviders k
    (OddZetaEulerMomentConstruction.canonicalGramProviders k hk)

/-- Constructed analytic structure for every intended odd exponent. -/
theorem canonicalStructuralProviders : ConjectureZetaOdd.StructuralProviders where
  positiveErrors := ODD_ZETA_POSITIVE_ERRORS
  halfContraction := ODD_ZETA_HALF_CONTRACTION

/-- The uniform endpoint has exactly the frozen arithmetic conjecture as input. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  UniformAdjacentAdmission.ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_ADJACENT_ADMISSION
    OddZetaEulerHankel.hankelRoot
    canonicalStructuralProviders.positiveErrors
    canonicalStructuralProviders.halfContraction h

end AttackOnZeta.OddZetaUniformStructuralClosure

namespace AttackOnZeta

/-- Public statement: the canonical odd-zeta conjecture implies all odd irrationality. -/
theorem CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL :
    CONJECTURE_ZETA_ODD → ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  OddZetaUniformStructuralClosure.ALL_ODD_ZETA_IRRATIONAL_OF_CONJECTURE_ZETA_ODD

end AttackOnZeta
