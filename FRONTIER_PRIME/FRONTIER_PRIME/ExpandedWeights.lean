import FRONTIER_PRIME.Expanded
import FRONTIER_PRIME.TripleWeights
import FRONTIER_PRIME.SplitWeights

/-! Instances of the frozen weight and summability statements. -/
namespace FrontierPrime.Expanded

theorem E01_closed : E01_TripleWeights :=
  FrontierPrime.FRONTIER_PRIME_TRIPLE_WEIGHTS

theorem E02_closed : E02_DepthStatement :=
  E02_of_E01 E01_closed

theorem E03_closed : E03_HitStatement :=
  E03_of_E02 E02_closed

theorem E04_closed : E04_SplitWeights :=
  FrontierPrime.FRONTIER_PRIME_SPLIT_WEIGHTS

theorem final_of_distribution (hd : E14_DistributionGoal) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_CONSTRUCTION ⟨E01_closed, E04_closed, hd⟩

end FrontierPrime.Expanded
