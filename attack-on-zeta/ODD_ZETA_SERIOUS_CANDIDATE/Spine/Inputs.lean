import Mathlib
import OddZetaConditional
import OddZetaConditional.Donors.PrimitiveGRH
import OddZetaConditional.Donors.SharpAHVRPNT

/-!
# ODD_ZETA_SERIOUS_CANDIDATE — explicit conditional inputs

No research axiom is declared here. Every assumption is a field or theorem
argument. The receiver uses the existing actual-zeta theorem in
OddZetaConditional. In particular, it does not import SoftAxioms and does
not inherit its global axiom declarations.

CX01 is the primitive Dirichlet GRH input together with the classical RH
input needed by the selected circle-realization interface.
CX02 is the project's sharp AHVRPNT input.
AX03 is the explicit determinant-phase family.
CX04 is the circle-realization provider, whose construction is allowed to
depend on CX01 and CX02.
BX30 is the quantitative Jensen lower-bound family.
CX05 is the weightwise mixed HVR packet family.

The theorem below makes all of these dependencies explicit.
-/ 

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidate

open AttackOnZeta
open LanglandsAssembly

/-- CX01: exact zero-line inputs used by the circle realization. -/
structure CX01 where
  primitiveDirichletGRH : PoissonLelong.PrimitiveDirichletGRH
  classicalRH : _root_.RiemannHypothesis

/-- CX02: the selected sharp AHVRPNT input. -/
structure CX02 where
  sharpAHVRPNT : AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL

/--
AX03 / CX04 / BX30 / CX05 provider bundle.

* phaseData is the project-local determinant/rounding family (AX03);
* circleRealization is the analytic adapter, with CX01 and CX02 explicit;
* jensenInput is the quantitative analytic lower bound (BX30);
* hvrPacket is the actual mixed packet with the exact circle readout (CX05).

No field is installed as a global axiom. An inhabitant is an explicit
conditional input supplied to the theorem.
-/
structure ConditionalInputs (R : CX01) (A : CX02) where
  phaseData : ∀ k : ℕ, 1 ≤ k → PhaseData k
  circleRealization : ∀ (k : ℕ) (hk : 1 ≤ k),
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL →
    PoissonLelong.PrimitiveDirichletGRH →
    _root_.RiemannHypothesis →
    CircleRealization (phaseData k hk)
  jensenInput : ∀ (k : ℕ) (hk : 1 ≤ k),
    JensenInput (phaseData k hk)
      (circleRealization k hk A.sharpAHVRPNT
        R.primitiveDirichletGRH R.classicalRH)
  hvrPacket : ∀ (k : ℕ) (hk : 1 ≤ k),
    Nonempty (HVRMixedPacket
      (circleRealization k hk A.sharpAHVRPNT
        R.primitiveDirichletGRH R.classicalRH))

end AttackOnZetaSeriousCandidate
