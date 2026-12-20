import FRONTIER_PRIME.SplitWeights.Construction

/-! The two finite statements in the component of the split-prime sieve
that precedes the arithmetic distribution estimate. -/

namespace FrontierPrime

theorem FRONTIER_PRIME_SPLIT_DIAGONAL : SplitDiagonalData :=
  SW.split_diagonal_data

theorem FRONTIER_PRIME_SPLIT_WEIGHTS : SplitWeights :=
  SW.split_weights

end FrontierPrime
