import FRONTIER_PRIME.ExpandedWeights
import FRONTIER_PRIME.ExpandedFields
import FRONTIER_PRIME.ExpandedEuler

/-! Native work check of the first eight frozen goals in one environment. -/
namespace FrontierPrime.Expanded

theorem E01_through_E08 :
    E01_TripleWeights ∧ E02_DepthStatement ∧ E03_HitStatement ∧ E04_SplitWeights ∧
    E05_SplittingCriterion ∧ E06_DegreeFactorization ∧ E07_DiscriminantBound ∧
    (∀ m n : ℕ, E08_EulerProduct m n) :=
  ⟨E01_closed, E02_closed, E03_closed, E04_closed, E05_closed, E06_closed,
    E07_closed, E08_closed⟩

#print axioms FrontierPrime.Expanded.E01_closed
#print axioms FrontierPrime.Expanded.E02_closed
#print axioms FrontierPrime.Expanded.E03_closed
#print axioms FrontierPrime.Expanded.E04_closed
#print axioms FrontierPrime.Expanded.E05_closed
#print axioms FrontierPrime.Expanded.E06_closed
#print axioms FrontierPrime.Expanded.E07_closed
#print axioms FrontierPrime.Expanded.E08_closed
#print axioms FrontierPrime.Expanded.E01_through_E08

end FrontierPrime.Expanded
