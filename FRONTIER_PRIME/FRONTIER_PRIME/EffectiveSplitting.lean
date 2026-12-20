import FRONTIER_PRIME.EffectiveSplitting.Modulus
import FRONTIER_PRIME.WeightsApplied

/-! Conditional reductions for the first-step tail. The three inputs are
ordinary propositions used as explicit hypotheses. -/

namespace FrontierPrime
open ES
set_option autoImplicit false

theorem FRONTIER_PRIME_OF_BINOMIAL_COUNT (arith : FieldBounds)
    (count : EffectiveBinomialCount) : RequestedStatements :=
  FRONTIER_PRIME_OF_MODULUS_BRIDGE (modulus_bridge arith count)

theorem FRONTIER_PRIME_EFFECTIVE_SPLITTING (arith : FieldBounds)
    (red : SplittingCriterion) (count : UniformChebotarev) : EffectiveSplitting :=
  effective_of_split_modulus (modulus_bridge arith (binomial_count_of_chebotarev red count))

theorem FRONTIER_PRIME_OF_CHEBOTAREV (arith : FieldBounds)
    (red : SplittingCriterion) (count : UniformChebotarev) : RequestedStatements :=
  FRONTIER_PRIME_REDUCED (FRONTIER_PRIME_EFFECTIVE_SPLITTING arith red count)

theorem FRONTIER_PRIME_TAIL_OF_CHEBOTAREV (arith : FieldBounds)
    (red : SplittingCriterion) (count : UniformChebotarev)
    (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_CX (FRONTIER_PRIME_EFFECTIVE_SPLITTING arith red count) hGRH

end FrontierPrime
