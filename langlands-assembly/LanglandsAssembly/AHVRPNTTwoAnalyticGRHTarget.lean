import LanglandsAssembly.AHVRPNTFixedTailEventualClosure
import LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel
import LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure
import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTTwoAnalyticGRHTarget

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTOnlyCompletionBridgeClosure
open AHVRPNTMovingAbelNumerics
open AHVRPNTMovingAbelCoarseKernel
open AHVRPNTFixedTailEventualClosure
open PoissonLelong

/-!
# Two-target normal form for the AHVRPNT-only GRH route

Native compact-test duality and the standard completion/reflection bridge were
already theoremically constructed.  The fixed-abscissa tail step is now also
theoremic in the eventual form actually needed for Cauchy convergence.

The remaining analytic frontier is therefore exactly:

1. moving-Abel arithmetic: turn the native local-L1 response bound into
   subpolynomial critical-boundary cancellation;
2. harmonic lift: turn fixed-abscissa L1 Cauchy control into the genuine
   holomorphic logarithmic-derivative response.

No fixed-tail provider remains in this target.
-/

/-- Exact two remaining analytic obligations. -/
def TwoAnalyticTargets : Prop :=
  AHVRPNTOnlyAxiomAssembly.MovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

/-- Character-level right-half-plane zero exclusion from the two targets. -/
theorem AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_TWO_TARGETS
    (M : AHVRPNTOnlyAxiomAssembly.MovingAbelTarget)
    (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget)
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      completion χ s ≠ 0 := by
  have hL1 : LocalL1Bound χ :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
      χ (ahvrpntUnconditional q χ hχ)
  have hSub : SubpolynomialCancellation χ :=
    MOVING_ABSCISSA_CANCELLATION_TRANSFER
      χ (M q χ hχ) hL1
  have hCauchy : FixedAbscissaCauchy χ :=
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE
      χ hSub
  obtain ⟨R⟩ := (H q χ hχ) hCauchy
  exact
    HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
      (completion χ) R.extension
      (completion_differentiable χ)
      (completion_two_ne_zero χ)
      R.analytic R.euler_identity

/-- Family-wide primitive Dirichlet GRH from exactly the two remaining targets. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS
    (h : TwoAnalyticTargets) :
    PrimitiveDirichletGRH := by
  apply RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    primitiveCompletionBridge
  intro q _ χ hχ
  exact
    AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_TWO_TARGETS
      h.1 h.2 χ hχ

/-- The closer raw moving-Abel interface plus harmonic lift. -/
def RawTwoAnalyticTargets : Prop :=
  RawMovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

theorem TWO_ANALYTIC_TARGETS_OF_RAW
    (h : RawTwoAnalyticTargets) :
    TwoAnalyticTargets :=
  ⟨MOVING_ABEL_TARGET_OF_RAW h.1, h.2⟩

theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_TWO_TARGETS
    (h : RawTwoAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS
    (TWO_ANALYTIC_TARGETS_OF_RAW h)

/-- The floor-loss-compatible coarse raw moving-Abel interface plus harmonic
lift is the most arithmetic-facing two-target formulation currently exposed. -/
def CoarseRawTwoAnalyticTargets : Prop :=
  CoarseRawMovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

theorem TWO_ANALYTIC_TARGETS_OF_COARSE_RAW
    (h : CoarseRawTwoAnalyticTargets) :
    TwoAnalyticTargets :=
  ⟨MOVING_ABEL_TARGET_OF_COARSE_RAW h.1, h.2⟩

theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_COARSE_RAW_TWO_TARGETS
    (h : CoarseRawTwoAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS
    (TWO_ANALYTIC_TARGETS_OF_COARSE_RAW h)

end AHVRPNTTwoAnalyticGRHTarget
end LanglandsAssembly
