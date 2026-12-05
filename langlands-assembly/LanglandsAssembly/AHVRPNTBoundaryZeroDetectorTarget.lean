import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTBoundaryZeroDetectorTarget

open AHVRPNTSharpCutoff
open PoissonLelong

/--
Only the two constructions needed before the boundary zero-detector shortcut.
No inhabitant is declared here.
-/
structure BoundaryAnalyticFrontier where
  duality :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ T : ℝ, 0 < T → LocalDualityProvider χ T
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ

/--
The proposed shorter analytic endpoint.

It says that subpolynomial L1 control of the literal critical-line sharp
Dirichlet-polynomial boundary sums is already strong enough to force every
primitive open-strip L-zero onto the critical line.
-/
def BoundaryZeroDetector : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
    SubpolynomialCancellation χ →
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re = (1 : ℝ) / 2

/--
AHVRPNT plus compact-cutoff duality and moving Abel control gives the
subpolynomial boundary estimate for every primitive character.
-/
theorem AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY
    (A : BoundaryAnalyticFrontier) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → SubpolynomialCancellation χ := by
  intro q _ χ hχ
  have hL1 :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS
      χ
      (ahvrpntUnconditional q χ hχ)
      (A.duality q χ hχ)
  exact
    MOVING_ABSCISSA_CANCELLATION_TRANSFER
      χ (A.movingAbel q χ hχ) hL1

/--
If the boundary zero-detector is proved theoremically, the AHVRPNT-only
Dirichlet-GRH spine needs only LocalDuality and MovingAbel before it.
-/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_BOUNDARY_DETECTOR
    (A : BoundaryAnalyticFrontier)
    (Z : BoundaryZeroDetector) :
    PrimitiveDirichletGRH := by
  intro q _ χ hχ ρ h0 h1 hz
  exact
    Z q χ hχ
      (AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY A q χ hχ)
      ρ h0 h1 hz

/--
The reduced shortcut target is existential only in the two analytic
construction families; BoundaryZeroDetector itself is intended to be a theorem.
-/
def AHVRPNTBoundaryShortcutTarget : Prop :=
  Nonempty BoundaryAnalyticFrontier ∧ BoundaryZeroDetector

theorem boundaryShortcutTarget_implies_GRH
    (h : AHVRPNTBoundaryShortcutTarget) :
    PrimitiveDirichletGRH := by
  rcases h.1 with ⟨A⟩
  exact AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_BOUNDARY_DETECTOR A h.2

#print axioms AHVRPNT_TO_SUBPOLYNOMIAL_BOUNDARY
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_BOUNDARY_DETECTOR
#print axioms boundaryShortcutTarget_implies_GRH

end AHVRPNTBoundaryZeroDetectorTarget
end LanglandsAssembly
