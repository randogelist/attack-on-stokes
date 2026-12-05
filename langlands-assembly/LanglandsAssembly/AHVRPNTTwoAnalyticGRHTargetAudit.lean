import LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTTwoAnalyticGRHTargetAudit

open AHVRPNTSharpCutoff
open AHVRPNTTwoAnalyticGRHTarget
open PoissonLelong

/-!
# Two-target AHVRPNT GRH audit

Native duality, eventual fixed-tail control, and the primitive completion bridge
are theorem-constructed.  Only moving Abel and harmonic lift remain ordinary
arguments.
-/

example
    (h : TwoAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS h

example
    (h : RawTwoAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_TWO_TARGETS h

example
    (h : CoarseRawTwoAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_COARSE_RAW_TWO_TARGETS h

#print axioms LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget.AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_TWO_TARGETS
#print axioms LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS
#print axioms LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_COARSE_RAW_TWO_TARGETS
#print axioms LanglandsAssembly.AHVRPNTFixedTailEventualClosure.nativeEventualFixedAbscissaTailControl
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.actualLocalDualityProvider
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.primitiveCompletionBridge

end AHVRPNTTwoAnalyticGRHTargetAudit
end LanglandsAssembly
