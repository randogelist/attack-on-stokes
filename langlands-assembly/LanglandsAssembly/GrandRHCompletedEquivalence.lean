import LanglandsAssembly.GrandRHTaylorEquivalence
import LanglandsAssembly.GrandRHNativeAnalyticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHCompletedEquivalence

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHFourierClosure GrandRHNativeCircle GrandRHNativeAAUR
  GrandRHNativeAnalyticClosure GrandRHTaylorEquivalence

/-!
# Completed automorphic equivalence with exact two-way coverage

The V6 native work-pass derives the exponential tail and forward Taylor
obstruction from the pole-aware prime-Cayley inputs. The reverse Cauchy
estimate supplies the remaining Taylor control under disk exactness.

One-way coverage is sufficient for the receiving implication but is not
sufficient to deduce an arithmetic bound for every encoded datum from
a theorem on the target universe. Surjectivity of the actual encoding
is stated separately for the reverse universe-level implication.
-/

theorem completedRH_iff_weightedL2_of_continuationInputs
    (A : AutomorphicData) (C : CompletedData A)
    (P : PrimeCayleyContinuationInputs A)
    (diskExact : ContinuationDiskExactness A P.continuation)
    (rightExact : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicWeightedL2 A :=
  completedRH_iff_automorphicWeightedL2 A C
    P.exponentialTail P.taylorObstruction
    (noRightZeroTaylorControl_of_continuation A P.continuation diskExact)
    rightExact

theorem completedRH_iff_aaur_of_continuationInputs
    (A : AutomorphicData) (C : CompletedData A)
    (P : PrimeCayleyContinuationInputs A)
    (diskExact : ContinuationDiskExactness A P.continuation)
    (rightExact : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicAAUR A :=
  (completedRH_iff_weightedL2_of_continuationInputs A C P diskExact rightExact).trans
    (automorphicAAUR_iff_weightedL2 A).symm

/-- The actual target-universe encoding covers every datum in the
arithmetic family. This is not implied by ExactCompletedCoverage,
which only encodes target-universe objects into the arithmetic family. -/
def ExhaustiveCompletedCoverage {A : AutomorphicData} {C : CompletedData A}
    {U : CompletedAutomorphicUniverse}
    (E : ExactCompletedCoverage C U) : Prop :=
  ∀ D : A.Datum,
    ∃ (K : U.base.NumberField) (n : ℕ) (hn : 0 < n)
      (π : U.base.Cuspidal K n), E.encode K n hn π = D

theorem completedRH_iff_on_of_exhaustiveCoverage
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U)
    (exhaustive : ExhaustiveCompletedCoverage E) :
    GRAND_RH_COMPLETED C ↔ GRAND_RH_COMPLETED_ON U := by
  constructor
  · exact completedRH_on_of_coverage C U E
  · intro h D ρ hz
    obtain ⟨K, n, hn, π, hD⟩ := exhaustive D
    apply h K n hn π ρ
    rw [← E.exactCompletion K n hn π ρ, hD]
    exact hz

/-- Conditional equivalence for all objects of an exactly realized
completed automorphic universe, with no external tail or Taylor field. -/
theorem GRAND_RH_COMPLETED_ON_IFF_WEIGHTED_L2
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U)
    (exhaustive : ExhaustiveCompletedCoverage E)
    (P : PrimeCayleyContinuationInputs A)
    (diskExact : ContinuationDiskExactness A P.continuation)
    (rightExact : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED_ON U ↔ AutomorphicWeightedL2 A :=
  (completedRH_iff_on_of_exhaustiveCoverage A C U E exhaustive).symm.trans
    (completedRH_iff_weightedL2_of_continuationInputs A C P diskExact rightExact)

theorem GRAND_RH_COMPLETED_ON_IFF_AAUR
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U)
    (exhaustive : ExhaustiveCompletedCoverage E)
    (P : PrimeCayleyContinuationInputs A)
    (diskExact : ContinuationDiskExactness A P.continuation)
    (rightExact : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED_ON U ↔ AutomorphicAAUR A :=
  (GRAND_RH_COMPLETED_ON_IFF_WEIGHTED_L2 A C U E exhaustive P diskExact rightExact).trans
    (automorphicAAUR_iff_weightedL2 A).symm

end GrandRHCompletedEquivalence
end LanglandsAssembly
