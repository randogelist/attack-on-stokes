import AttackOnCollatz.AHVRSupportFrontierAExchange27
import DirectBasinClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Explicit receiver for the structurally merged FRONTIER_A witness

The support exchange remains in `AHVRSupportFrontierAExchange27`.  This module
adds only the independently stated predecessor-density premise and applies the
direct fixed-basin closure.  No literature declaration is consumed here.
-/

namespace FrontierAUncoveredReturnExchangeWitness27

/-- The structurally merged support witness plus the explicit predecessor-density
premise yields the root shortcut Collatz statement. -/
theorem collatzConjecture_of_predecessorDensity
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzConjecture := by
  apply W.collatzConjecture_of_frontierClosure
  intro hFrontier
  exact CollatzDirectBasin.ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    hFrontier hPred

end FrontierAUncoveredReturnExchangeWitness27

/-- Public explicit-premise closure endpoint. -/
theorem FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzConjecture :=
  W.collatzConjecture_of_predecessorDensity hPred

end AttackOnCollatz
