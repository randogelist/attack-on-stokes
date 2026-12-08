import AttackOnCollatz.AHVRSupportFrontierAUnifiedDensity27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# One structurally unified FRONTIER_A limit-exchange witness

The witness records exactly the finite return certificate and the two explicit
analytic receivers.  Its one smallness field may be supplied on the saturated
bad-uncovered return support.  The module derives every equivalent frontier:

* actual restart-layer `FRONTIER_A`;
* the root Collatz conjecture;
* cofinal successful generated prime checks;
* zero generated cutoff defect at every scale;
* zero lower harmonic density of generated-check failures;
* the generated all-cutoff finite batch family.
-/

structure FrontierAUnifiedLimitExchangeWitness27 where
  certificate : DefectLexReturnCertificate27
  checked : certificate.check = true
  predecessorDensity : CollatzHypothesisDischarge.ActualPredecessorDensity
  primeSupportReceiver : AHVRPNTMazurPrimeSupportReceiver27
  saturatedUncoveredSmall :
    CofinalSaturatedBadUncoveredHarmonicSmall27 certificate

namespace FrontierAUnifiedLimitExchangeWitness27

/-- The unified witness contains the original structural harmonic witness. -/
def structuralWitness (W : FrontierAUnifiedLimitExchangeWitness27) :
    FrontierAUncoveredReturnExchangeWitness27 where
  certificate := W.certificate
  checked := W.checked
  supportSmall := W.saturatedUncoveredSmall

/-- The unified witness establishes the actual restart-layer frontier. -/
theorem actualFrontier (W : FrontierAUnifiedLimitExchangeWitness27) :
    CollatzActualProfile.ActualFrontier :=
  W.structuralWitness.actualFrontier

/-- The unified witness proves the root Collatz conjecture through the explicit
predecessor-density closure. -/
theorem collatzConjecture (W : FrontierAUnifiedLimitExchangeWitness27) :
    CollatzConjecture :=
  (COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
    W.certificate W.checked W.predecessorDensity).1
      W.saturatedUncoveredSmall

/-- The same witness supplies successful generated prime batches at arbitrarily
large cutoffs. -/
theorem cofinalGeneratedChecks (W : FrontierAUnifiedLimitExchangeWitness27) :
    CofinalGeneratedPrimeBatchChecks27 :=
  (COFINAL_SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_COFINAL_GENERATED_PRIME_CHECKS_27
    W.certificate W.checked W.predecessorDensity W.primeSupportReceiver).1
      W.saturatedUncoveredSmall

/-- The generated cutoff defect vanishes at every finite scale. -/
theorem generatedDefectZero (W : FrontierAUnifiedLimitExchangeWitness27) :
    ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0 := by
  apply all_zero_generatedPrimeBatchDefect27_of_cofinalZero
  exact (COFINAL_ZERO_GENERATED_PRIME_BATCH_DEFECT_IFF_CHECKS_27).2
    W.cofinalGeneratedChecks

/-- The generated finite checker succeeds at every cutoff for some finite fuel. -/
theorem generatedBatchFamily (W : FrontierAUnifiedLimitExchangeWitness27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  generatedPrimeBatchFamily27_of_cofinalChecks W.cofinalGeneratedChecks

/-- The generated-check failure support has zero lower normalized harmonic
mass. -/
theorem generatedFailureHarmonicSmall
    (W : FrontierAUnifiedLimitExchangeWitness27) :
    CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  (SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    W.certificate W.checked W.predecessorDensity W.primeSupportReceiver).1
      W.saturatedUncoveredSmall

/-- The generated all-cutoff family recovers prime-start Collatz. -/
theorem primeSupport (W : FrontierAUnifiedLimitExchangeWitness27) :
    FrontierAPrimeSupportCollatz27 :=
  (FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY).2
    W.generatedBatchFamily

end FrontierAUnifiedLimitExchangeWitness27

/-- Construct the same unified witness from generated-failure harmonic
smallness instead of the saturated-uncovered harmonic formulation. -/
noncomputable def FrontierAUnifiedLimitExchangeWitness27.ofGeneratedFailureSmall
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27)
    (hSmall : CofinalGeneratedPrimeFailureHarmonicSmall27) :
    FrontierAUnifiedLimitExchangeWitness27 where
  certificate := C
  checked := hcheck
  predecessorDensity := hPred
  primeSupportReceiver := hReceiver
  saturatedUncoveredSmall :=
    (SATURATED_UNCOVERED_HARMONIC_SMALL_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
      C hcheck hPred hReceiver).2 hSmall

/-- Public structurally unified endpoint. -/
theorem FRONTIER_A_UNIFIED_LIMIT_EXCHANGE_WITNESS_27_IMPLIES_COLLATZ
    (W : FrontierAUnifiedLimitExchangeWitness27) :
    CollatzConjecture :=
  W.collatzConjecture

end AttackOnCollatz
