import AttackOnCollatz.AHVRSupportFrontierAClosure27
import AttackOnCollatz.AHVRSupportTwentySevenBridge

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The structurally merged FRONTIER_A witness and explicit predecessor-density
premise yield strict prime-coalescence descent. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ W hPred)

/-- The same witness yields a compatible tower of finite Boolean-checked
prime-coalescence batches. -/
theorem nonempty_nestedPrimeBatches_of_frontierAUncoveredReturnExchange27
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ W hPred)

end AttackOnCollatz
