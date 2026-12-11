import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.ArithmeticContradiction

/-!
# ODD_ZETA_SERIOUS_CANDIDATE — KGRH-only conditional formalization

The public theorem has one conjectural input, CX03. BX10 is exposed as
an explicit established-theorem bridge for differentiating the Euler
product on Re(s)>1. The progression divergence input is reused from
Mathlib.NumberTheory.LSeries.PrimesInAP.

No global research axiom, sorry, or target-equivalent weak KGRH premise
is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/-- Canonical conditional all-odd-zeta theorem, on the actual Riemann zeta. -/
theorem ODD_ZETA_SERIOUS_CANDIDATE_PUBLIC
    (CX03 : KGRHStrongCofinal)
    (BX10 : BX10Family) :
    ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k) :=
  ODD_ZETA_SERIOUS_CANDIDATE CX03 BX10


/-- The selected zeta(7) theorem with only the k=3 cofinal KGRH slice. -/
theorem ZETA7_KGRH_CONDITIONAL_PUBLIC
    (CX03_7 : KGRHStrongCofinalSeven)
    (BX10_7 : BX10SevenFamily) :
    Irrational (AttackOnZeta.oddZeta 3) :=
  zeta7_irrational_of_KGRHStrongCofinalSeven CX03_7 BX10_7

#check ZETA7_KGRH_CONDITIONAL_PUBLIC
#print axioms ZETA7_KGRH_CONDITIONAL_PUBLIC

#check ODD_ZETA_SERIOUS_CANDIDATE_PUBLIC
#print axioms ODD_ZETA_SERIOUS_CANDIDATE_PUBLIC

end AttackOnZetaSeriousCandidateKGRH
