import LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTThreeAnalyticGRHTargetAudit

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTStandardCompletionBridge
open AHVRPNTFourAnalyticGRHTarget
open AHVRPNTThreeAnalyticGRHTarget
open PoissonLelong

/-!
# Three-target AHVRPNT primitive-GRH frontier audit

The local-duality field must be supplied by the actual finite-response
construction, not by an axiom.  The completion anchor and primitive completion
bridge remain theorem-constructed by the standard completion module.

The only remaining research fields are moving Abel control, fixed-tail control,
and the harmonic/holomorphic lift.
-/

/-- Family-wide local duality is now a theorem. -/
example : AHVRPNTOnlyAxiomAssembly.LocalDualityTarget :=
  LOCAL_DUALITY_TARGET_NATIVE

/-- A three-field closure expands to the canonical four-field closure. -/
example (A : ThreeAnalyticClosure) : FourAnalyticClosure :=
  A.toFourAnalyticClosure

/-- Conversely no information except the now-theoremic duality field is lost. -/
example (A : FourAnalyticClosure) : ThreeAnalyticClosure :=
  threeAnalyticClosureOfFour A

/-- Exact existential equivalence between the old and new research targets. -/
example :
    Nonempty FourAnalyticClosure ↔ Nonempty ThreeAnalyticClosure :=
  nonemptyFourAnalyticClosure_iff_nonemptyThreeAnalyticClosure

/-- The reduced closure contains exactly three named obligations. -/
example :
    Nonempty ThreeAnalyticClosure ↔ ThreeAnalyticTargets :=
  nonemptyThreeAnalyticClosure_iff_threeTargets

/-- AHVRPNT plus those three constructions reaches primitive Dirichlet GRH. -/
example (A : ThreeAnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_THREE_ANALYTIC A

/-- The old four-target and new three-target existential statements coincide. -/
example :
    AHVRPNTOnlyPrimitiveDirichletGRHTarget ↔
      AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget :=
  FOUR_TARGET_IFF_THREE_TARGET

/-- Exact current proposition-level normal form. -/
example :
    AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget ↔ ThreeAnalyticTargets :=
  THREE_TARGET_IFF_THREE_ANALYTIC_OBLIGATIONS

#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_APPROX_RESPONSE_CONTINUOUS
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.actualLocalDualityProvider
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.LOCAL_DUALITY_TARGET_NATIVE
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.ThreeAnalyticClosure.toFourAnalyticClosure
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.nonemptyFourAnalyticClosure_iff_nonemptyThreeAnalyticClosure
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.nonemptyThreeAnalyticClosure_iff_threeTargets
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_THREE_ANALYTIC
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.FOUR_TARGET_IFF_THREE_TARGET
#print axioms LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget.THREE_TARGET_IFF_THREE_ANALYTIC_OBLIGATIONS
#print axioms LanglandsAssembly.AHVRPNTStandardCompletionBridge.standardAnchor
#print axioms LanglandsAssembly.AHVRPNTStandardCompletionBridge.standardPrimitiveCompletionBridge
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end AHVRPNTThreeAnalyticGRHTargetAudit
end LanglandsAssembly
