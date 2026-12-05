import LanglandsAssembly.AHVRPNTMovingAbelNumerics
import LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure
import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTBoundaryRightZeroDetector

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTOnlyCompletionBridgeClosure
open AHVRPNTMovingAbelNumerics
open PoissonLelong

/-!
# Boundary cancellation to right-zero exclusion

After native compact-test duality, the remaining three analytic targets have
the logical shape

  moving Abel -> subpolynomial critical-boundary cancellation
  fixed tail + harmonic lift -> right-half-plane zero exclusion.

The second pair can therefore be compressed into a single exact endpoint:
subpolynomial cancellation of the literal boundary sums implies that the
copied primitive completion has no zero with real part > 1/2.

This is deliberately a right-zero detector rather than a full critical-line
detector. The latter would silently include the contragredient/reflection
step. Reflection is already theoremically supplied by the standard primitive
completion bridge.

No inhabitant of the detector is asserted here.
-/

/-- The precise composite endpoint of fixed-tail control and the holomorphic
response lift. -/
def BoundaryRightZeroDetector : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
    SubpolynomialCancellation χ →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      completion χ s ≠ 0

/-- The two old analytic targets canonically construct the right-zero detector. -/
theorem BOUNDARY_RIGHT_ZERO_DETECTOR_OF_FIXED_TAIL_AND_HARMONIC
    (F : AHVRPNTOnlyAxiomAssembly.FixedTailTarget)
    (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget) :
    BoundaryRightZeroDetector := by
  intro q _ χ hχ hSub
  have hCauchy :
      FixedAbscissaCauchy χ :=
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY
      χ (F q χ hχ) hSub
  obtain ⟨R⟩ := (H q χ hχ) hCauchy
  exact
    HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
      (completion χ) R.extension
      (completion_differentiable χ)
      (completion_two_ne_zero χ)
      R.analytic R.euler_identity

/-- Native local duality plus a moving-Abel family gives subpolynomial
cancellation for every primitive character from the standing AHVRPNT input. -/
theorem AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY_NATIVE_DUALITY
    (M : AHVRPNTOnlyAxiomAssembly.MovingAbelTarget) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → SubpolynomialCancellation χ := by
  intro q _ χ hχ
  have hL1 : LocalL1Bound χ :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
      χ (ahvrpntUnconditional q χ hχ)
  exact
    MOVING_ABSCISSA_CANCELLATION_TRANSFER
      χ (M q χ hχ) hL1

/-- The compressed two-node analytic route to primitive Dirichlet GRH. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_MOVING_ABEL_AND_RIGHT_DETECTOR
    (M : AHVRPNTOnlyAxiomAssembly.MovingAbelTarget)
    (Z : BoundaryRightZeroDetector) :
    PrimitiveDirichletGRH := by
  apply RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    primitiveCompletionBridge
  intro q _ χ hχ
  exact
    Z q χ hχ
      (AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY_NATIVE_DUALITY
        M q χ hχ)

/-- Replacing the public moving-Abel target by the closer raw partial-summation
target leaves only two named research obligations. -/
def RawBoundaryRightTwoTargets : Prop :=
  RawMovingAbelTarget ∧ BoundaryRightZeroDetector

theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_MOVING_AND_RIGHT_DETECTOR
    (h : RawBoundaryRightTwoTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_MOVING_ABEL_AND_RIGHT_DETECTOR
    (MOVING_ABEL_TARGET_OF_RAW h.1) h.2

/-- The original fixed-tail + harmonic pair is one sufficient construction of
the compressed second target. -/
theorem RAW_MOVING_FIXED_TAIL_HARMONIC_TO_GRH
    (R : RawMovingAbelTarget)
    (F : AHVRPNTOnlyAxiomAssembly.FixedTailTarget)
    (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_MOVING_AND_RIGHT_DETECTOR
    ⟨R, BOUNDARY_RIGHT_ZERO_DETECTOR_OF_FIXED_TAIL_AND_HARMONIC F H⟩

end AHVRPNTBoundaryRightZeroDetector
end LanglandsAssembly
