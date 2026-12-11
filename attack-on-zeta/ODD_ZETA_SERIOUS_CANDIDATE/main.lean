import ODD_ZETA_SERIOUS_CANDIDATE.Spine.ConditionalReceiver

/-!
# ODD_ZETA_SERIOUS_CANDIDATE

Conditional theorem for every positive odd zeta value. The theorem does not
assume odd-zeta irrationality, KGRH, or the target-equivalent weak KGRH
criterion. Its analytic and HVR inputs remain explicit.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidate

/-- The canonical conditional conclusion:
CX01 + CX02 + the explicit phase/circle/Jensen/HVR provider bundle
imply irrationality of every actual odd Riemann-zeta value. -/
theorem ODD_ZETA_SERIOUS_CANDIDATE
    (R : CX01) (A : CX02)
    (I : ConditionalInputs R A) :
    ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k) :=
  allOdd_of_explicit_inputs R A I

/-- The complete input-dependent theorem is the only public endpoint
of this target module. -/
#check ODD_ZETA_SERIOUS_CANDIDATE
#print axioms ODD_ZETA_SERIOUS_CANDIDATE

end AttackOnZetaSeriousCandidate
