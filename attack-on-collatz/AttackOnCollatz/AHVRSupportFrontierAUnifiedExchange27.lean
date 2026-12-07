import AttackOnCollatz.AHVRSupportFrontierAEquivalence27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedCofinal27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Unified harmonic/prime-check exchange

For one locally checked modulo-27 return certificate, the saturated-uncovered
harmonic frontier and the cofinal generated prime checker become the same
criterion after exposing predecessor density and the exact AHVRPNT/Mazur
prime-support receiver. No legacy analytic aggregate enters this module.
-/

/-- The harmonic support frontier is exactly cofinal successful generated prime
checking under the explicit closure inputs. -/
theorem COFINAL_SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔
      CofinalGeneratedPrimeBatchChecks27 := by
  calc
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture :=
      COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
        C hcheck hPred
    _ ↔ CofinalGeneratedPrimeBatchChecks27 :=
      AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_COFINAL_GENERATED_CHECKS_27
        hReceiver

/-- Equivalent three-way frontier statement, retaining Collatz explicitly as
the middle proposition. -/
theorem FRONTIER_A_HARMONIC_COLLATZ_GENERATED_PRIME_TRIPLE_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    (CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture) ∧
    (CollatzConjecture ↔ CofinalGeneratedPrimeBatchChecks27) := by
  constructor
  · exact COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
      C hcheck hPred
  · exact AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_COFINAL_GENERATED_CHECKS_27
      hReceiver

end AttackOnCollatz
