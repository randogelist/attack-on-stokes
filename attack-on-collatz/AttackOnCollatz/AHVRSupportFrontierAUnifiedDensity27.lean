import AttackOnCollatz.AHVRSupportFrontierAUnifiedExchange27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedHarmonic27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Unified harmonic density statement

This module identifies the two analytic zero-density frontiers directly:

* harmonic mass of the saturated bad-uncovered first-return support;
* harmonic mass of the generated prime-check failure support.

All external closure inputs remain visible in the theorem signature.
-/

/-- Cofinal successful generated checks are exactly cofinal zero normalized
harmonic density of generated-check failures. -/
theorem COFINAL_GENERATED_CHECKS_IFF_FAILURE_HARMONIC_SMALL_27 :
    CofinalGeneratedPrimeBatchChecks27 ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  COFINAL_ZERO_GENERATED_PRIME_BATCH_DEFECT_IFF_CHECKS_27.symm.trans
    GENERATED_PRIME_FAILURE_HARMONIC_SMALL_IFF_COFINAL_ZERO_DEFECT_27.symm

/-- Direct analytical density equivalence between the modulo-27 return support
and the generated prime-check failure support. -/
theorem SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  (COFINAL_SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    C hcheck hPred hMazur hVariance).trans
      COFINAL_GENERATED_CHECKS_IFF_FAILURE_HARMONIC_SMALL_27

/-- Four equivalent frontiers packaged as one conjunction. -/
theorem FRONTIER_A_UNIFIED_HARMONIC_DENSITY_QUADRUPLE_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    (CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture) ∧
    (CollatzConjecture ↔ CofinalGeneratedPrimeBatchChecks27) ∧
    (CofinalGeneratedPrimeBatchChecks27 ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27) := by
  refine ⟨?_, ?_, COFINAL_GENERATED_CHECKS_IFF_FAILURE_HARMONIC_SMALL_27⟩
  · exact COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
      C hcheck hPred
  · exact collatzConjecture_iff_publishedOrdinaryCollatz.trans
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
        hMazur hVariance)

end AttackOnCollatz
