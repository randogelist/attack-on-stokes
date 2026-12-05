import LanglandsAssembly.AHVRPNTFourAnalyticGRHTarget
import LanglandsAssembly.AHVRPNTOnlyAxiomAssembly
import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTThreeAnalyticGRHTarget

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTStandardCompletionBridge
open AHVRPNTFourAnalyticGRHTarget
open PoissonLelong

/-!
# Three-analytic-target AHVRPNT primitive-GRH frontier

The sharp-cutoff duality module constructs the formerly external
LocalDualityProvider directly from the finite arithmetic response.
The standard completion bridge independently discharges the nonzero anchor,
primitive L-zero readout, and reflection.

Consequently the AHVRPNT-only primitive-Dirichlet-GRH frontier now consists of
exactly three analytic construction targets:

* moving-width Abel control;
* fixed-abscissa tail control;
* harmonic/holomorphic response lift.

No inhabitant of any of these three targets is declared here.
-/

/-- The formerly open family-wide local-duality target is theoremically closed. -/
theorem LOCAL_DUALITY_TARGET_NATIVE :
    AHVRPNTOnlyAxiomAssembly.LocalDualityTarget := by
  intro q _ χ hχ T hT
  exact actualLocalDualityProvider χ T

/-- Reduced analytic closure after native local duality and standard completion
normalization are removed from the frontier. -/
structure ThreeAnalyticClosure where
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ
  fixedTail :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaTailControl χ
  harmonicLift :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ

/-- Expand the three-field closure to the canonical four-field object using the
native duality provider. -/
def ThreeAnalyticClosure.toFourAnalyticClosure
    (A : ThreeAnalyticClosure) :
    FourAnalyticClosure where
  duality := by
    intro q _ χ hχ T hT
    exact actualLocalDualityProvider χ T
  movingAbel := A.movingAbel
  fixedTail := A.fixedTail
  harmonicLift := A.harmonicLift

/-- Forgetting the now-theoremic duality field goes in the other direction. -/
def threeAnalyticClosureOfFour
    (A : FourAnalyticClosure) :
    ThreeAnalyticClosure where
  movingAbel := A.movingAbel
  fixedTail := A.fixedTail
  harmonicLift := A.harmonicLift

/-- The canonical four-field target and the new three-field target are
logically equivalent because the duality field has been constructed. -/
theorem nonemptyFourAnalyticClosure_iff_nonemptyThreeAnalyticClosure :
    Nonempty FourAnalyticClosure ↔ Nonempty ThreeAnalyticClosure := by
  constructor
  · rintro ⟨A⟩
    exact ⟨threeAnalyticClosureOfFour A⟩
  · rintro ⟨A⟩
    exact ⟨A.toFourAnalyticClosure⟩

/-- Exact three-target conjunction for independent proof development. -/
def ThreeAnalyticTargets : Prop :=
  AHVRPNTOnlyAxiomAssembly.MovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.FixedTailTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

/-- Three target propositions build the reduced closure record. -/
def threeAnalyticClosureOfTargets
    (h : ThreeAnalyticTargets) :
    ThreeAnalyticClosure where
  movingAbel := h.1
  fixedTail := h.2.1
  harmonicLift := h.2.2

/-- Conversely, every reduced closure exposes exactly those three targets. -/
theorem threeTargetsOfClosure
    (A : ThreeAnalyticClosure) :
    ThreeAnalyticTargets :=
  ⟨A.movingAbel, A.fixedTail, A.harmonicLift⟩

theorem nonemptyThreeAnalyticClosure_iff_threeTargets :
    Nonempty ThreeAnalyticClosure ↔ ThreeAnalyticTargets := by
  constructor
  · rintro ⟨A⟩
    exact threeTargetsOfClosure A
  · intro h
    exact ⟨threeAnalyticClosureOfTargets h⟩

/-- AHVRPNT alone plus the three remaining analytic constructions yields
primitive Dirichlet GRH. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_THREE_ANALYTIC
    (A : ThreeAnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_ANALYTIC
    A.toFourAnalyticClosure

/-- Exact current AHVRPNT-only primitive-GRH target. -/
def AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget : Prop :=
  Nonempty ThreeAnalyticClosure

theorem THREE_TARGET_IMP_PRIMITIVE_DIRICHLET_GRH
    (h : AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget) :
    PrimitiveDirichletGRH := by
  rcases h with ⟨A⟩
  exact AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_THREE_ANALYTIC A

/-- The old four-target existential and the three-target existential are now
the same research target. -/
theorem FOUR_TARGET_IFF_THREE_TARGET :
    AHVRPNTOnlyPrimitiveDirichletGRHTarget ↔
      AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget :=
  nonemptyFourAnalyticClosure_iff_nonemptyThreeAnalyticClosure

/-- Proposition-level normal form: the current GRH target is precisely the
three remaining analytic obligations. -/
theorem THREE_TARGET_IFF_THREE_ANALYTIC_OBLIGATIONS :
    AHVRPNTOnlyPrimitiveDirichletGRHThreeTarget ↔ ThreeAnalyticTargets :=
  nonemptyThreeAnalyticClosure_iff_threeTargets

end AHVRPNTThreeAnalyticGRHTarget
end LanglandsAssembly
