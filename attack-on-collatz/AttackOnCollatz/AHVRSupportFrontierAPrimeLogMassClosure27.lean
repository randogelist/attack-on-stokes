import AttackOnCollatz.AHVRSupportFrontierAActualGeneratedDensity27
import AttackOnCollatz.AHVRSupportFrontierAPrimePredecessorLogMass27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Concrete AHVRPNT logarithmic-response closure

The abstract one-way prime-support receiver is discharged by cofinal positivity
of the logarithmic prime-predecessor response in every eligible bad basin.
The resulting theorems identify full Collatz and `ActualFrontier` with the
cofinal generated-check and generated-failure-density criteria.
-/

/-- Cofinal logarithmic prime-predecessor response identifies full Collatz with
cofinal generated finite checks. -/
theorem PRIME_LOG_MASS_COLLATZ_IFF_COFINAL_GENERATED_CHECKS_27
    (hLogMass : EligibleBadBasinPrimeTailLogMassCofinal27) :
    CollatzConjecture ↔ CofinalGeneratedPrimeBatchChecks27 :=
  AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_COFINAL_GENERATED_CHECKS_27
    (ahvrpntMazurPrimeSupportReceiver27_of_primeLogMass hLogMass)

/-- Cofinal logarithmic prime-predecessor response identifies full Collatz with
zero lower harmonic density of generated-check failures. -/
theorem PRIME_LOG_MASS_COLLATZ_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    (hLogMass : EligibleBadBasinPrimeTailLogMassCofinal27) :
    CollatzConjecture ↔ CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    (ahvrpntMazurPrimeSupportReceiver27_of_primeLogMass hLogMass)

/-- With predecessor density and the concrete logarithmic response,
`ActualFrontier` is exactly cofinal successful generated checking. -/
theorem PRIME_LOG_MASS_FRONTIER_A_IFF_COFINAL_GENERATED_CHECKS_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hLogMass : EligibleBadBasinPrimeTailLogMassCofinal27) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeBatchChecks27 :=
  FRONTIER_A_IFF_COFINAL_GENERATED_PRIME_CHECKS_27 hPred
    (ahvrpntMazurPrimeSupportReceiver27_of_primeLogMass hLogMass)

/-- With predecessor density and the concrete logarithmic response,
`ActualFrontier` is exactly zero lower harmonic density of generated failures. -/
theorem PRIME_LOG_MASS_FRONTIER_A_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hLogMass : EligibleBadBasinPrimeTailLogMassCofinal27) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  FRONTIER_A_IFF_GENERATED_PRIME_FAILURE_HARMONIC_SMALL_27 hPred
    (ahvrpntMazurPrimeSupportReceiver27_of_primeLogMass hLogMass)

end AttackOnCollatz
