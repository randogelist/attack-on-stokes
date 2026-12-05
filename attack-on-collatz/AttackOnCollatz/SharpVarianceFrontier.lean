import AttackOnCollatz.SharpPrincipalBridge
import AttackOnCollatz.DiscreteVarianceBlocks
import AttackOnCollatz.OneInputFrontier

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Exact remaining classical analytical provider, on the literal
continuous Chebyshev windows. No provider inhabitant is declared here. -/
def RHToContinuousDyadicVariance : Prop :=
  RiemannHypothesis → ContinuousDyadicVarianceBound

theorem AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance) :
    FixedWindowVarianceRate :=
  fixedWindowVarianceRate_of_continuousBlocks
    (hBlocks (SharpPrincipal.principal_sharp_implies_RH hSharp))

/-- The sharp capstone with the remaining classical block theorem explicit.
The intended one-premise endpoint is NOT yet asserted. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_of_principal_sharp_and_blocks
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input
    (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

end AttackOnCollatz
