import OddZetaConditional.ConjectureZetaOddAxiomInput

/-!
# Remote native work-check target for the explicit odd-zeta axiom input

This file is prepared for the explicitly assigned native E worker only.
The assistant must not execute it locally. It imports the axiom-input module
and the complete frozen spine; the commands expose endpoint types and their full
transitive axiom dependencies in the remote diagnostics.

A successful native work check would validate these declarations relative
to the printed assumptions. It would not prove CONJECTURE_ZETA_ODD, supply
StructuralProviders, or constitute final certification.

PREPARED_SOURCE: no Lean execution or work-check result is claimed here.
-/

set_option autoImplicit false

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
