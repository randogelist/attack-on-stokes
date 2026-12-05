import AttackOnCollatz.MinimumCoupling
import AttackOnCollatz.FiniteReindex
import AttackOnCollatz.Transfer

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Removes the finite reindexing and prefix assumptions from the initial
receiving theorem. The genuinely analytic/dynamical adapters remain visible.
Source proof candidate only; native compilation and audit are outstanding. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_native_finite
    (hRH : RiemannHypothesis)
    (hCoal : Coalescence2026)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH)
    (hDynamics : DynamicsAdapter) (hArithmetic : ArithmeticAdapter) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_of_rh_inputs hRH hCoal
    native_prefix_input hSieve hCount hSelberg hCheb hDynamics hArithmetic
    native_finite_reindexing

end AttackOnCollatz
