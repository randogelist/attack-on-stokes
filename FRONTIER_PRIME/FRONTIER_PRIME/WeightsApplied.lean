import FRONTIER_PRIME.main
import FRONTIER_PRIME.TripleWeights
import FRONTIER_PRIME.SplitWeights
import FRONTIER_PRIME.SplitWeights.Distribution

/-! Specializations of the original theorems. The analytic implication
from the restricted zero law to uniform split counts remains explicit. -/

namespace FrontierPrime

theorem FRONTIER_PRIME_OF_SPLIT_PROGRESSIONS (h : SplitProgressions) :
    RealTailStatement :=
  real_tail_of_nat (exceptional_of_progressions FRONTIER_PRIME_SPLIT_WEIGHTS h)

theorem FRONTIER_PRIME_OF_UNIFORM_SPLIT_COUNT (h : UniformSplitCount) :
    RealTailStatement :=
  FRONTIER_PRIME_OF_SPLIT_PROGRESSIONS (progressions_of_uniform h)

theorem FRONTIER_PRIME_TAIL_OF_KUMMER (analytic : EffectiveSplitting)
    (h : KummerLaw) : RealTailStatement :=
  FRONTIER_PRIME_KUMMER FRONTIER_PRIME_SPLIT_WEIGHTS analytic h

theorem FRONTIER_PRIME_TAIL_OF_CX (analytic : EffectiveSplitting)
    (h : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_CX FRONTIER_PRIME_SPLIT_WEIGHTS analytic h

/-- Only the analytic bridge is an argument here. The Dedekind hypothesis
remains inside the second conjunct of RequestedStatements. -/
theorem FRONTIER_PRIME_REDUCED (analytic : EffectiveSplitting) :
    RequestedStatements :=
  FRONTIER_PRIME FRONTIER_PRIME_TRIPLE_WEIGHTS FRONTIER_PRIME_SPLIT_WEIGHTS analytic

/-- A sufficient distribution estimate stated for one modulus at a time. -/
theorem FRONTIER_PRIME_OF_MODULUS_ESTIMATE (h : SplitModulusEstimate) :
    RealTailStatement :=
  FRONTIER_PRIME_OF_UNIFORM_SPLIT_COUNT (uniform_of_split_modulus h)

theorem FRONTIER_PRIME_OF_MODULUS_BRIDGE (analytic : KummerLaw → SplitModulusEstimate) :
    RequestedStatements :=
  FRONTIER_PRIME_REDUCED (effective_of_split_modulus analytic)

end FrontierPrime
