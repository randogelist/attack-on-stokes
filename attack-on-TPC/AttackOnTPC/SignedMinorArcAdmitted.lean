import AttackOnTPC.SignedMinorArcCore

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.SignedMinorArc

namespace AttackOnTPC.SignedMinorArc.Admitted

/-!
DUMMY / CONDITIONAL NATIVE WORK CHECK.
The genuine outstanding arithmetic estimate is a named axiom.
Classical analytic premises are exposed separately and may be passed
as arguments rather than admitted. The prior shifted-edge axiom is
not imported; edge saturation must be derived by the new receiver.
-/

axiom AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN : ActualSignedMinorArcProvider

/-- A separate package for the classical analytic proof obligations. -/
axiom AX_CLASSICAL_MINOR_ARC_PLUMBING : ClassicalArcProviders

/-- Only the new arithmetic axiom is admitted here, in addition to
the existing standing AHVRPNT input. Classical providers remain
explicit theorem arguments. -/
theorem AXIOMATIC_TPC_OF_SIGNED_MINOR_ARC
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (D : PrimitiveDirichletCoverage U) (hURH : UNIVERSAL_RH_PLUS U)
    (P : ClassicalArcProviders) : TwinPrimeConjecture :=
  UNIVERSAL_EDGE_TO_TPC
    (UNIVERSAL_RH_AHVRPNT_SIGNED_MINOR_ARC_CLOSURE U C D hURH
      ahvrpntUnconditional P AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN)

/-- Full conditional receiving object, with the classical provider
package also admitted, but Universal RH and coverage still explicit. -/
theorem AXIOMATIC_UNIVERSAL_RH_SIGNED_MINOR_ARC_CLOSURE
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (D : PrimitiveDirichletCoverage U) (hURH : UNIVERSAL_RH_PLUS U) :
    UniversalEdgeConclusions :=
  UNIVERSAL_RH_AHVRPNT_SIGNED_MINOR_ARC_CLOSURE U C D hURH
    ahvrpntUnconditional AX_CLASSICAL_MINOR_ARC_PLUMBING
    AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN

theorem AXIOMATIC_UNIVERSAL_RH_TO_TPC_VIA_MINOR_ARCS
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (D : PrimitiveDirichletCoverage U) (hURH : UNIVERSAL_RH_PLUS U) :
    TwinPrimeConjecture :=
  UNIVERSAL_EDGE_TO_TPC (AXIOMATIC_UNIVERSAL_RH_SIGNED_MINOR_ARC_CLOSURE U C D hURH)

#print axioms SIGNED_MARGIN_INVARIANT_OF_EXACT_READOUT
#print axioms POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN
#print axioms TPC_OF_SIGNED_MINOR_ARC_MARGIN
#print axioms UNIVERSAL_RH_AHVRPNT_SIGNED_MINOR_ARC_CLOSURE
#print axioms AXIOMATIC_TPC_OF_SIGNED_MINOR_ARC
#print axioms AXIOMATIC_UNIVERSAL_RH_TO_TPC_VIA_MINOR_ARCS

end AttackOnTPC.SignedMinorArc.Admitted
