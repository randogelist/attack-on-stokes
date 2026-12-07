import AttackOnCollatz.AHVRSupportFrontierAGeneratedHarmonic27
import AttackOnCollatz.AHVRSupportFrontierAExchange27
import DirectBasinClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Actual FRONTIER_A as generated prime-check density

This is the direct limit-exchange receiver. Under explicit predecessor density
and one AHVRPNT/Mazur prime-support receiver, the actual restart-layer frontier
is equivalent to:

* cofinally successful generated finite prime checks;
* cofinal zero generated cutoff defect;
* zero lower normalized harmonic density of generated-check failures.
-/

/-- ActualFrontier is exactly the root shortcut Collatz statement, after making
the ordinary/shortcut bridge explicit. -/
theorem ACTUAL_FRONTIER_IFF_ROOT_COLLATZ_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzActualProfile.ActualFrontier ↔ CollatzConjecture :=
  (CollatzDirectBasin.ACTUAL_FRONTIER_IFF_COLLATZ_NO_TAO hPred).trans
    frontierACollatz_iff_rootCollatzConjecture

/-- Direct generated-check characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeBatchChecks27 :=
  (ACTUAL_FRONTIER_IFF_ROOT_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_COFINAL_GENERATED_CHECKS_27
      hReceiver)

/-- Direct scalar-defect characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_COFINAL_ZERO_GENERATED_PRIME_DEFECT_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalZeroGeneratedPrimeBatchDefect27 :=
  (ACTUAL_FRONTIER_IFF_ROOT_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_COFINAL_ZERO_GENERATED_DEFECT_27
      hReceiver)

/-- Direct analytical density characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_GENERATED_PRIME_FAILURE_HARMONIC_SMALL_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  (ACTUAL_FRONTIER_IFF_ROOT_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
      hReceiver)

end AttackOnCollatz
