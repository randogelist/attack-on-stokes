import AttackOnCollatz.AHVRSupportFrontierAGeneratedHarmonic27
import AttackOnCollatz.AHVRSupportTwentySevenBridge
import DirectBasinClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Actual FRONTIER_A as generated prime-check density

This is the direct limit-exchange receiver.  Under the explicit predecessor
and AHVRPNT/Mazur inputs, the actual restart-layer frontier is equivalent to:

* cofinally successful generated finite prime checks;
* cofinal zero generated cutoff defect;
* zero lower normalized harmonic density of generated-check failures.
-/

/-- ActualFrontier is exactly the published ordinary Collatz statement, after
making the ordinary/shortcut bridges explicit. -/
theorem ACTUAL_FRONTIER_IFF_PUBLISHED_ORDINARY_COLLATZ_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzActualProfile.ActualFrontier ↔ PublishedOrdinaryCollatz :=
  (CollatzDirectBasin.ACTUAL_FRONTIER_IFF_COLLATZ_NO_TAO hPred).trans
    (frontierACollatz_iff_rootCollatzConjecture.trans
      collatzConjecture_iff_publishedOrdinaryCollatz)

/-- Direct generated-check characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeBatchChecks27 :=
  (ACTUAL_FRONTIER_IFF_PUBLISHED_ORDINARY_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
      hMazur hVariance)

/-- Direct scalar-defect characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_COFINAL_ZERO_GENERATED_PRIME_DEFECT_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalZeroGeneratedPrimeBatchDefect27 :=
  (ACTUAL_FRONTIER_IFF_PUBLISHED_ORDINARY_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_ZERO_GENERATED_DEFECT_27
      hMazur hVariance)

/-- Direct analytical density characterization of the actual restart frontier. -/
theorem FRONTIER_A_IFF_GENERATED_PRIME_FAILURE_HARMONIC_SMALL_27
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    CollatzActualProfile.ActualFrontier ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  (ACTUAL_FRONTIER_IFF_PUBLISHED_ORDINARY_COLLATZ_27 hPred).trans
    (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
      hMazur hVariance)

end AttackOnCollatz
