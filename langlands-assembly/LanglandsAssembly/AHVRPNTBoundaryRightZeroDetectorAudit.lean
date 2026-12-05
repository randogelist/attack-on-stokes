import LanglandsAssembly.AHVRPNTBoundaryRightZeroDetector

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTBoundaryRightZeroDetectorAudit

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTOnlyCompletionBridgeClosure
open AHVRPNTMovingAbelNumerics
open AHVRPNTBoundaryRightZeroDetector
open PoissonLelong

/-!
# Boundary right-zero detector audit

The detector is an ordinary theorem argument. Native duality and the standard
completion/reflection bridge are theorem-constructed. The compressed frontier
therefore exposes only moving-Abel arithmetic and the boundary right-zero
detector.
-/

example
    (F : AHVRPNTOnlyAxiomAssembly.FixedTailTarget)
    (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget) :
    BoundaryRightZeroDetector :=
  BOUNDARY_RIGHT_ZERO_DETECTOR_OF_FIXED_TAIL_AND_HARMONIC F H

example
    (M : AHVRPNTOnlyAxiomAssembly.MovingAbelTarget) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → SubpolynomialCancellation χ :=
  AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY_NATIVE_DUALITY M

example
    (M : AHVRPNTOnlyAxiomAssembly.MovingAbelTarget)
    (Z : BoundaryRightZeroDetector) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_MOVING_ABEL_AND_RIGHT_DETECTOR M Z

example
    (h : RawBoundaryRightTwoTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_MOVING_AND_RIGHT_DETECTOR h

#print axioms LanglandsAssembly.AHVRPNTBoundaryRightZeroDetector.BOUNDARY_RIGHT_ZERO_DETECTOR_OF_FIXED_TAIL_AND_HARMONIC
#print axioms LanglandsAssembly.AHVRPNTBoundaryRightZeroDetector.AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY_NATIVE_DUALITY
#print axioms LanglandsAssembly.AHVRPNTBoundaryRightZeroDetector.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_MOVING_ABEL_AND_RIGHT_DETECTOR
#print axioms LanglandsAssembly.AHVRPNTBoundaryRightZeroDetector.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_MOVING_AND_RIGHT_DETECTOR
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.actualLocalDualityProvider
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.primitiveCompletionBridge
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end AHVRPNTBoundaryRightZeroDetectorAudit
end LanglandsAssembly
