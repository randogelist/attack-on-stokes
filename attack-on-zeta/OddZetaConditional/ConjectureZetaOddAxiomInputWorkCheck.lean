import OddZetaConditional.ConjectureZetaOddAxiomInput

/-!
# Remote native work-check target for the explicit odd-zeta axiom input

This file is prepared for the explicitly assigned native E worker only.
The assistant must not execute it locally. It imports the axiom-input module
and the complete frozen spine; the commands expose endpoint types and their full
transitive axiom dependencies in the remote diagnostics.

A successful native work check validates these declarations relative to
the printed assumptions. The uniform structural providers are constructed
inside the imported source. The implication and axiom-input examples below
require the exact all-odd signature, with no extra structural argument.
The check does not prove CONJECTURE_ZETA_ODD or constitute final certification.

PREPARED_SOURCE: no Lean execution or work-check result is claimed here.
-/

set_option autoImplicit false

example : AttackOnZeta.CONJECTURE_ZETA_ODD →
    ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k) :=
  AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL

example : ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k) :=
  AttackOnZeta.ConjectureZetaOddAxiomInput.ALL_ODD_ZETA_IRRATIONAL

#check AttackOnZeta.OddZetaUniformStructuralClosure.canonicalStructuralProviders
#check AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.OddZetaUniformStructuralClosure.canonicalStructuralProviders
#print axioms AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL

#check AttackOnZeta.CONJECTURE_ZETA_ODD
#print AttackOnZeta.CONJECTURE_ZETA_ODD
#check AttackOnZeta.ConjectureZetaOddAxiomInput.conjectureZetaOdd
#check AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_ADJACENT_ADMISSION
#check AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_CROSS_ADMISSION
#check AttackOnZeta.ConjectureZetaOddAxiomInput.DIAGONAL_CERTIFICATES
#check AttackOnZeta.ConjectureZetaOddAxiomInput.ZETA7_IRRATIONAL
#check AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_SCORE_SATURATION
#check AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_COFINAL_ARITHMETIC_SLOPES
#check AttackOnZeta.ConjectureZetaOddAxiomInput.ALL_ODD_ZETA_IRRATIONAL

#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.conjectureZetaOdd
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_ADJACENT_ADMISSION
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_CROSS_ADMISSION
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.DIAGONAL_CERTIFICATES
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.ZETA7_IRRATIONAL
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_SCORE_SATURATION
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.UNIFORM_COFINAL_ARITHMETIC_SLOPES
#print axioms AttackOnZeta.ConjectureZetaOddAxiomInput.ALL_ODD_ZETA_IRRATIONAL
