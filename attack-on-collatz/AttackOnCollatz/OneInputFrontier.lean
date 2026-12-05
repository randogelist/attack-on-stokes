import AttackOnCollatz.TwoInputFrontier
import AttackOnCollatz.CoalescenceProvider

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Source candidate: all dynamical and sieve inputs now have proof bodies.
The literal arithmetic fixed-window variance is the sole premise. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input
    (hV : FixedWindowVarianceRate) : TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_two_inputs native_balancedCoalescenceEstimate hV

theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_one_input
    (hV : ShortIntervalMeanSquare) : TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input (fixedWindowVarianceRate_of_selberg hV)

theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_RH_one_bridge
    (hRH : RiemannHypothesis) (hSelberg : SelbergFromRH) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_one_input (hSelberg hRH)

end AttackOnCollatz
