import LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure
import LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTHarmonicOnlyGRHTarget

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelDiscreteReadoutClosure
open AHVRPNTTwoAnalyticGRHTarget
open PoissonLelong

/-!
# One-target normal form for the direct AHVRPNT-only GRH route

Native compact-test duality, the moving-Abel norm readout, eventual fixed-tail
control, and the standard completion/reflection bridge are all theoremically
constructed in the current source graph.

The only remaining ordinary analytic argument in the direct route is therefore

  HarmonicLiftTarget.

This target receives fixed-abscissa local-L1 Cauchy control and must construct
the genuine holomorphic logarithmic-derivative response on Re(s)>1/2.

No GRH, RH, PLSI, HVR, Ramanujan, or right-zero conclusion is stored in this
target.
-/

/-- Exact remaining target. -/
abbrev HarmonicOnlyTarget : Prop :=
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

/-- Character-level right-zero exclusion from the sole remaining target. -/
theorem AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_HARMONIC_LIFT
    (H : HarmonicOnlyTarget)
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      completion χ s ≠ 0 :=
  AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION_OF_TWO_TARGETS
    MOVING_ABEL_TARGET_NATIVE H χ hχ

/-- Primitive Dirichlet GRH from the sole remaining harmonic-lift target. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_HARMONIC_LIFT
    (H : HarmonicOnlyTarget) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC_TARGETS
    ⟨MOVING_ABEL_TARGET_NATIVE, H⟩

end AHVRPNTHarmonicOnlyGRHTarget
end LanglandsAssembly
