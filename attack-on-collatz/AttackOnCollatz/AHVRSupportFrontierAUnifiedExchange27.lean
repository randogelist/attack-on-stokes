import AttackOnCollatz.AHVRSupportFrontierAEquivalence27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedCofinal27
import AttackOnCollatz.AHVRSupportTwentySevenBridge

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Unified harmonic/prime-check exchange

For one locally checked modulo-27 return certificate, the saturated-uncovered
harmonic frontier and the cofinal generated prime checker become the same
criterion after exposing the two analytic inputs used by the existing closure
routes.  This is the structural merge of the two limit-exchange witnesses.
-/

/-- The harmonic support frontier is exactly cofinal successful generated prime
checking, under the explicit predecessor-density and AHVRPNT/Mazur inputs. -/
theorem COFINAL_SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔
      CofinalGeneratedPrimeBatchChecks27 := by
  calc
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture :=
      COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
        C hcheck hPred
    _ ↔ PublishedOrdinaryCollatz :=
      collatzConjecture_iff_publishedOrdinaryCollatz
    _ ↔ CofinalGeneratedPrimeBatchChecks27 :=
      AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
        hMazur hVariance

/-- Equivalent three-way frontier statement, retaining Collatz explicitly as
the middle proposition. -/
theorem FRONTIER_A_HARMONIC_COLLATZ_GENERATED_PRIME_TRIPLE_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    (CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture) ∧
    (CollatzConjecture ↔ CofinalGeneratedPrimeBatchChecks27) := by
  constructor
  · exact COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
      C hcheck hPred
  · exact collatzConjecture_iff_publishedOrdinaryCollatz.trans
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
        hMazur hVariance)

end AttackOnCollatz
