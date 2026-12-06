import OddZetaConditional.ConjectureZetaOddSpine

/-!
# Explicit axiom input for the frozen odd-zeta conjecture

This opt-in module introduces exactly one new research axiom: an inhabitant
of AttackOnZeta.CONJECTURE_ZETA_ODD. The frozen proposition and its canonical
Euler--Hankel family are unchanged. Importing the ordinary conjecture or
consequence modules does not import this axiom-input module.

The main all-odd irrationality endpoint uses the constructed uniform
structural providers internally. Its seventh-zeta specialization follows
from the same uniform implication. No structural, QQRH, or RH axiom is
introduced. The existing score and slope adapters retain their
explicit-provider interfaces.

PREPARED_SOURCE: file preparation and static inspection only. The companion
WorkCheck target is intended for the explicitly assigned remote native worker.
No local Lean/Lake execution, local kernel audit, native pass, or final
certification is claimed. Full transitive axiom dependencies are to be printed
by that remote WorkCheck, not inferred from the number of declarations here.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjectureZetaOddAxiomInput

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

/-- The explicitly requested axiom input, inhabiting the existing frozen proposition. -/
axiom conjectureZetaOdd : AttackOnZeta.CONJECTURE_ZETA_ODD

/-- The axiom supplies the canonical admission at every intended odd weight. -/
theorem UNIFORM_ADJACENT_ADMISSION :
    ∀ k : ℕ, 1 ≤ k → AdjacentAdmission (OddZetaEulerHankel.hankelRoot k) :=
  conjectureZetaOdd

/-- The exact integer cross-numerator formulation needs no structural provider. -/
theorem UNIFORM_CROSS_ADMISSION :
    ∀ k : ℕ, 1 ≤ k → CrossAdmission (OddZetaEulerHankel.hankelRoot k) :=
  (ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION).mp
    conjectureZetaOdd

/-- Every finite diagonal batch follows through the exact certificate equivalence. -/
theorem DIAGONAL_CERTIFICATES : ConjectureZetaOddCertificates.DiagonalCertificates :=
  (ConjectureZetaOddCertificates.CONJECTURE_ZETA_ODD_IFF_DIAGONAL_CERTIFICATES).mp
    conjectureZetaOdd

/-- Actual seventh-zeta irrationality, with the research axiom as its input. -/
theorem ZETA7_IRRATIONAL : Irrational (oddZeta 3) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    conjectureZetaOdd 3 (by omega)

/-- The uniform score conclusion retains the full structural package explicitly. -/
theorem UNIFORM_SCORE_SATURATION
    (hstruct : ConjectureZetaOdd.StructuralProviders) :
    ∀ k : ℕ, 1 ≤ k → ScoreSaturation (OddZetaEulerHankel.hankelRoot k) :=
  (ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION
    (fun k hk J n =>
      (ConjectureZetaOdd.StructuralProviders.cost_pos hstruct k hk J n).le)).mp
    conjectureZetaOdd

/-- Cofinality still uses positive costs supplied by the structural package. -/
theorem UNIFORM_COFINAL_ARITHMETIC_SLOPES
    (hstruct : ConjectureZetaOdd.StructuralProviders) :
    ∀ k : ℕ, 1 ≤ k → CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k) :=
  (ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES
    (fun k hk J n =>
      ConjectureZetaOdd.StructuralProviders.cost_pos hstruct k hk J n)).mp
    conjectureZetaOdd

/-- The constructed uniform structure leaves only the explicit conjecture axiom. -/
theorem ALL_ODD_ZETA_IRRATIONAL :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL conjectureZetaOdd

end AttackOnZeta.ConjectureZetaOddAxiomInput
