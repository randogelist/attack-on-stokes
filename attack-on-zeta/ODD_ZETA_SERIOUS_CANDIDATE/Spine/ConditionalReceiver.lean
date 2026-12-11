import ODD_ZETA_SERIOUS_CANDIDATE.Spine.Inputs

/-!
# Conditional all-odd receiver

This module contains only the implication from the explicit input bundle
to the actual odd-zeta irrationality target. The analytic providers remain
arguments; no provider is converted into an axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidate

open AttackOnZeta
open LanglandsAssembly

/-- The actual universal odd-zeta target. -/
def AllOddZetaIrrational : Prop :=
  ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k)

/-- The existing per-weight HVR/GP/AHVRPNT receiver, with every input
made explicit through CX01, CX02 and ConditionalInputs. -/
theorem allOdd_of_explicit_inputs
    (R : CX01) (A : CX02)
    (I : ConditionalInputs R A) :
    AllOddZetaIrrational := by
  intro k hk
  obtain ⟨H⟩ := I.hvrPacket k hk
  exact AttackOnZeta.HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY hk
    (I.phaseData k hk)
    (I.circleRealization k hk A.sharpAHVRPNT
      R.primitiveDirichletGRH R.classicalRH)
    (I.jensenInput k hk) H

end AttackOnZetaSeriousCandidate
