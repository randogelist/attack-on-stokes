import LanglandsAssembly.AHVRPNTMovingAbelNumerics

set_option autoImplicit false
noncomputable section

open Filter

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelNumericsAudit

open AHVRPNTSharpCutoff
open AHVRPNTThreeAnalyticGRHTarget
open AHVRPNTMovingAbelNumerics

/-!
# Moving-Abel numerical contraction audit

The shrinking-width coefficient is theoremically reduced to the fixed one-third
prefix contraction.  The remaining RawMovingAbelControl is an arithmetic
partial-summation interface; no inhabitant is selected here.
-/

/-- Width tends to zero without any arithmetic assumption. -/
example : Tendsto width atTop (𝓝 0) :=
  width_tendsto_zero

/-- Natural Abel coefficient is eventually at most one third. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      width X < ε ∧
      width X / (ε - width X) ≤ (1 : ℝ) / 3 :=
  eventually_width_ratio_le_one_third ε hε

/-- Raw arithmetic Abel control implies the published control. -/
example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (R : RawMovingAbelControl χ) :
    MovingAbelControl χ :=
  movingAbelControlOfRaw χ R

/-- Family-wide raw control closes the old family-wide target. -/
example :
    RawMovingAbelTarget →
      AHVRPNTOnlyAxiomAssembly.MovingAbelTarget :=
  MOVING_ABEL_TARGET_OF_RAW

/-- The raw formulation plus fixed tail and harmonic lift still reaches GRH. -/
example (h : RawThreeAnalyticTargets) :
    PoissonLelong.PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_THREE_TARGETS h

#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.width_tendsto_zero
#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.eventually_width_ratio_le_one_third
#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.movingAbelControlOfRaw
#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.MOVING_ABEL_TARGET_OF_RAW
#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.THREE_ANALYTIC_TARGETS_OF_RAW
#print axioms LanglandsAssembly.AHVRPNTMovingAbelNumerics.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_THREE_TARGETS
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end AHVRPNTMovingAbelNumericsAudit
end LanglandsAssembly
