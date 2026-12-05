import AttackOnCollatz.SieveScalar
import AttackOnCollatz.DyadicSieveTransfer

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The previously external dyadic class estimate now has a complete
source-level construction from finite square-sieve algebra. -/
theorem native_dyadicClassUpper : DyadicClassUpper := by
  refine ⟨144,by norm_num,?_⟩
  intro X t r hX hscale hr
  exact dyadicClassCount_uniform_bound X t r hX hscale hr

theorem native_primeResidueUpper : PrimeResidueUpper :=
  primeResidueUpper_of_dyadicClassUpper native_dyadicClassUpper

/-- The literal two-input frontier receiver. Both remaining inputs are
explicit propositions, not global axioms introduced in this module.
A compiler pass would establish a conditional work result only. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_two_inputs
    (hCoal : BalancedCoalescenceEstimate)
    (hV : FixedWindowVarianceRate) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_three_inputs hCoal native_primeResidueUpper hV

theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_two_inputs
    (hCoal : BalancedCoalescenceEstimate)
    (hV : ShortIntervalMeanSquare) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_two_inputs hCoal
    (fixedWindowVarianceRate_of_selberg hV)

theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_RH_reduced
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSelberg : SelbergFromRH) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_two_inputs hCoal (hSelberg hRH)

end AttackOnCollatz
