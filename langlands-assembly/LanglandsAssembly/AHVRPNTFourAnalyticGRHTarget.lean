import LanglandsAssembly.AHVRPNTStandardCompletionBridge

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFourAnalyticGRHTarget

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTStandardCompletionBridge
open PoissonLelong

/--
The reduced research frontier after discharging the standard completion
normalization, reflection, zero readout, and nonzero anchor.
No inhabitant is declared here.
-/
structure FourAnalyticClosure where
  duality :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ T : ℝ, 0 < T → LocalDualityProvider χ T
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ
  fixedTail :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaTailControl χ
  harmonicLift :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ

/-- Add only the standard Euler anchor; no extra arithmetic axiom enters. -/
def toGRHAnalyticClosure (A : FourAnalyticClosure) :
    GRHAnalyticClosure where
  duality := A.duality
  movingAbel := A.movingAbel
  fixedTail := A.fixedTail
  harmonicLift := A.harmonicLift
  anchor := standardAnchor

/--
AHVRPNT alone, plus the four analytic constructions, gives primitive
Dirichlet GRH.  The completion bridge is the standard theoremic bridge.
-/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_ANALYTIC
    (A : FourAnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_CORE
    (toGRHAnalyticClosure A)
    standardPrimitiveCompletionBridge

/--
The actual reduced target is existential.  A conditional theorem taking
`A : FourAnalyticClosure` does not close it.
-/
def AHVRPNTOnlyPrimitiveDirichletGRHTarget : Prop :=
  Nonempty FourAnalyticClosure

theorem target_implies_primitiveDirichletGRH
    (h : AHVRPNTOnlyPrimitiveDirichletGRHTarget) :
    PrimitiveDirichletGRH := by
  rcases h with ⟨A⟩
  exact AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_ANALYTIC A

#print axioms standardAnchor
#print axioms standardPrimitiveCompletionBridge
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_ANALYTIC
#print axioms target_implies_primitiveDirichletGRH

end AHVRPNTFourAnalyticGRHTarget
end LanglandsAssembly
