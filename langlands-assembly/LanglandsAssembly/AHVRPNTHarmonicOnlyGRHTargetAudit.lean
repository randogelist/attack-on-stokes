import LanglandsAssembly.AHVRPNTHarmonicOnlyGRHTarget

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTHarmonicOnlyGRHTargetAudit

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelDiscreteReadoutClosure
open AHVRPNTHarmonicOnlyGRHTarget
open PoissonLelong

/-!
# Harmonic-only AHVRPNT GRH frontier audit

The current source graph constructs local duality, moving Abel, eventual
fixed-tail control, and the primitive completion bridge theoremically.

This audit deliberately does not assert an inhabitant of HarmonicOnlyTarget.
It verifies only the exact one-target implication and the dependency surface.
-/

example
    (H : HarmonicOnlyTarget) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_HARMONIC_LIFT H

example :
    AHVRPNTOnlyAxiomAssembly.MovingAbelTarget :=
  MOVING_ABEL_TARGET_NATIVE

#print axioms LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure.MOVING_ABEL_TARGET_NATIVE
#print axioms LanglandsAssembly.AHVRPNTHarmonicOnlyGRHTarget.AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_HARMONIC_LIFT
#print axioms LanglandsAssembly.AHVRPNTHarmonicOnlyGRHTarget.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_HARMONIC_LIFT

end AHVRPNTHarmonicOnlyGRHTargetAudit
end LanglandsAssembly
