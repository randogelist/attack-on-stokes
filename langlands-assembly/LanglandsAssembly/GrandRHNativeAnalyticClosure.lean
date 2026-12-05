import LanglandsAssembly.GrandRHLaguerreEnvelope
import LanglandsAssembly.GrandRHTaylorObstruction
import LanglandsAssembly.GrandRHNativeAAUR
import LanglandsAssembly.GrandRHPoleRegularization

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHNativeAnalyticClosure

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHNativeCircle GrandRHNativeAAUR GrandRHPrimeTail
  GrandRHLaguerreEnvelope GrandRHTaylorObstruction

/-!
# Minimal conditional AAUR and weighted arithmetic closure

The finite binomial envelope and the exact Cayley readout discharge
the former external LaguerreTailEnvelope and TaylorObstruction fields.
No historical HVR, AHVRPNT or QQRH axiom is used in the intended
dependency path. The prime coefficient identity, absolute prime
moment, actual holomorphy, center nonvanishing, exact coverage and
arithmetic cancellation estimate remain explicit hypotheses.
-/

/-- The standard analytic input without a separate tail envelope,
Taylor obstruction or right-zero readout field. -/
structure PrimeCayleyAnalyticInputs (A : AutomorphicData) : Prop where
  primeIdentity : PrimeLaguerreIdentity A
  absoluteMoment : AbsolutePrimeMomentSummability A
  holomorphic :
    ∀ D : A.Datum, AnalyticOnNhd ℂ (cayleyRegularized A D) (Metric.ball 0 1)
  centerNonzero : ∀ D : A.Datum, cayleyRegularized A D 0 ≠ 0

theorem PrimeCayleyAnalyticInputs.exponentialTail
    {A : AutomorphicData} (P : PrimeCayleyAnalyticInputs A) :
    ExponentialTail A :=
  exponentialTail_of_primeIdentity_and_absoluteMoment A P.primeIdentity P.absoluteMoment

theorem PrimeCayleyAnalyticInputs.taylorObstruction
    {A : AutomorphicData} (P : PrimeCayleyAnalyticInputs A) :
    TaylorObstruction A :=
  taylorObstruction_of_holomorphy A P.holomorphic P.centerNonzero

/-- Only the explicit Euler/Taylor identity, absolute moment,
holomorphic setup and exact coverage accompany the arithmetic L2
criterion. No inhabitant of the universal arithmetic criterion is asserted. -/
theorem GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_ANALYTIC_INPUTS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : PrimeCayleyAnalyticInputs A)
    (h : AutomorphicWeightedL2 A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U coverage
    P.exponentialTail P.taylorObstruction h

/-- Actual unitary circle-orbit representation gives the same
conditional receiver, with both analytical reductions internalized. -/
theorem GRAND_RH_COMPLETED_FROM_AAUR_AND_ANALYTIC_INPUTS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : PrimeCayleyAnalyticInputs A)
    (h : AutomorphicAAUR A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_AAUR A C U coverage
    P.exponentialTail P.taylorObstruction h


/-- Analytic data allowing genuine removable-singularity values.
The arithmetic coefficient identity and the absolute prime moment
are unchanged from the registered statistic. -/
structure PrimeCayleyContinuationInputs (A : AutomorphicData) where
  primeIdentity : PrimeLaguerreIdentity A
  absoluteMoment : AbsolutePrimeMomentSummability A
  continuation : GrandRHPoleRegularization.CayleyHolomorphicContinuation A

theorem PrimeCayleyContinuationInputs.exponentialTail
    {A : AutomorphicData} (P : PrimeCayleyContinuationInputs A) :
    ExponentialTail A :=
  exponentialTail_of_primeIdentity_and_absoluteMoment A P.primeIdentity P.absoluteMoment

theorem PrimeCayleyContinuationInputs.taylorObstruction
    {A : AutomorphicData} (P : PrimeCayleyContinuationInputs A) :
    TaylorObstruction A :=
  GrandRHPoleRegularization.taylorObstruction_of_continuation A P.continuation

/-- Pole-aware arithmetic receiver with both scalar analytic reductions
internalized. No historical project axiom is supplied or invoked. -/
theorem GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_CONTINUATION_INPUTS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : PrimeCayleyContinuationInputs A)
    (h : AutomorphicWeightedL2 A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U coverage
    P.exponentialTail P.taylorObstruction h

theorem GRAND_RH_COMPLETED_FROM_AAUR_AND_CONTINUATION_INPUTS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : PrimeCayleyContinuationInputs A)
    (h : AutomorphicAAUR A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_AAUR A C U coverage
    P.exponentialTail P.taylorObstruction h

end GrandRHNativeAnalyticClosure
end LanglandsAssembly
