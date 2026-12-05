import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyAxiomAssembly

open AHVRPNTSharpCutoff
open PoissonLelong

/--
The sole nonstandard arithmetic axiom admitted by this assembly.
Its inhabitant is the already-visible literal sharp AHVRPNT endpoint.
-/
abbrev AHVRPNTOnlyAxiom : Prop := AHVRPNT_UNCONDITIONAL

theorem AHVRPNT_ONLY_AXIOM : AHVRPNTOnlyAxiom :=
  ahvrpntUnconditional

/-- First elimination target: construct the compact-cutoff duality operator. -/
def LocalDualityTarget : Type 1 :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
    ∀ T : ℝ, 0 < T → LocalDualityProvider χ T

/-- Second elimination target: prove the moving-width Abel inequality. -/
def MovingAbelTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → MovingAbelControl χ

/-- Third elimination target: prove fixed-abscissa tail control. -/
def FixedTailTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → FixedAbscissaTailControl χ

/-- Fourth elimination target: construct the holomorphic response limit. -/
def HarmonicLiftTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → HarmonicAnalyticLift χ

/-- Fifth elimination target: identify the literal completion with a Dirichlet PLSI harness. -/
def ExactNormalizationTarget : Type 1 :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ExactDirichletNormalization χ

/--
All analytic proof obligations collected as data.  This structure is not an
axiom and no inhabitant is declared here.  The major target is not considered
closed until a concrete inhabitant is constructed theoremically.
-/
structure AnalyticClosure where
  duality : LocalDualityTarget
  movingAbel : MovingAbelTarget
  fixedTail : FixedTailTarget
  harmonicLift : HarmonicLiftTarget
  normalization : ExactNormalizationTarget

/-- Assemble the character-level provider required by the existing sharp theorem. -/
def characterProviders
    (A : AnalyticClosure)
    (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    CharacterSharpCutoffProviders χ where
  duality := A.duality q χ hχ
  movingAbel := A.movingAbel q χ hχ
  fixedTail := A.fixedTail q χ hχ
  harmonicLift := A.harmonicLift q χ hχ
  normalization := A.normalization q χ hχ

/--
Primitive Dirichlet PLSI for an explicitly constructed analytic closure.
This theorem consumes the single AHVRPNT axiom and no target RH/GRH axiom.
-/
def DirichletPLSIConclusion (A : AnalyticClosure) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive),
    SpectralConservation
      ((A.normalization q χ hχ).harness.data)

theorem AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE
    (A : AnalyticClosure) :
    DirichletPLSIConclusion A := by
  intro q _ χ hχ
  exact AHVRPNT_CHARACTER_TO_PLSI_CONSERVATION
    χ
    (characterProviders A q χ hχ)
    (AHVRPNT_ONLY_AXIOM q χ hχ)

/-- The same constructed provider family also yields primitive Dirichlet GRH. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_ANALYTIC_CLOSURE
    (A : AnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_SHARP_CUTOFF_TO_GRH
    (fun q _ χ hχ => characterProviders A q χ hχ)
    AHVRPNT_ONLY_AXIOM

/--
Final target proposition.  Unlike the conditional theorem above, this requires
existence of an actual analytic closure object; passing the target therefore
cannot be achieved by leaving the five providers as theorem parameters.
-/
def AHVRPNTOnlyDirichletPLSITarget : Prop :=
  ∃ A : AnalyticClosure, DirichletPLSIConclusion A

/-- Assembly constructor.  It is intentionally conditional until AnalyticClosure is built. -/
theorem assembleTarget
    (A : AnalyticClosure) :
    AHVRPNTOnlyDirichletPLSITarget :=
  ⟨A, AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE A⟩

/--
Equivalent five-target formulation used for parallel proof development.
No target is admitted by this theorem.
-/
theorem analyticClosure_of_targets
    (h1 : LocalDualityTarget)
    (h2 : MovingAbelTarget)
    (h3 : FixedTailTarget)
    (h4 : HarmonicLiftTarget)
    (h5 : ExactNormalizationTarget) :
    Nonempty AnalyticClosure :=
  ⟨{
    duality := h1
    movingAbel := h2
    fixedTail := h3
    harmonicLift := h4
    normalization := h5
  }⟩

#print axioms AHVRPNT_ONLY_AXIOM
#print axioms AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_ANALYTIC_CLOSURE
#print axioms assembleTarget
#print axioms analyticClosure_of_targets

end AHVRPNTOnlyAxiomAssembly
end LanglandsAssembly
