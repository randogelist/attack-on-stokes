import LanglandsAssembly.AHVRPNTOnlyAxiomAssembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyAxiomAssemblyAudit

open AHVRPNTOnlyAxiomAssembly
open AHVRPNTSharpCutoff
open PoissonLelong

/-- The arithmetic root is exactly the literal premise-free AHVRPNT proposition. -/
example : AHVRPNTOnlyAxiom :=
  AHVRPNT_ONLY_AXIOM

/-- The five analytic obligations remain visible as separate targets. -/
example (A : AnalyticClosure) : LocalDualityTarget :=
  A.duality

example (A : AnalyticClosure) : MovingAbelTarget :=
  A.movingAbel

example (A : AnalyticClosure) : FixedTailTarget :=
  A.fixedTail

example (A : AnalyticClosure) : HarmonicLiftTarget :=
  A.harmonicLift

example (A : AnalyticClosure) : ExactNormalizationTarget :=
  A.normalization

/-- A constructed closure yields the full primitive Dirichlet PLSI family. -/
example (A : AnalyticClosure) :
    DirichletPLSIConclusion A :=
  AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE A

/-- The same closure yields primitive Dirichlet GRH. -/
example (A : AnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_ANALYTIC_CLOSURE A

/--
The final target is existential: a pass must supply an actual AnalyticClosure
object, not leave the providers as theorem hypotheses.
-/
example (A : AnalyticClosure) :
    AHVRPNTOnlyDirichletPLSITarget :=
  assembleTarget A

#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
#print axioms AHVRPNT_ONLY_AXIOM
#print axioms AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_ANALYTIC_CLOSURE
#print axioms assembleTarget
#print axioms analyticClosure_of_targets

end AHVRPNTOnlyAxiomAssemblyAudit
end LanglandsAssembly
