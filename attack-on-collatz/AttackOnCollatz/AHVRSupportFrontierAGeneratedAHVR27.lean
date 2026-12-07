import AttackOnCollatz.AHVRSupportFrontierAGeneratedFamily27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Explicit AHVRPNT/Mazur receiver for generated prime checks

The broad legacy analytic import tree is deliberately absent.  Its exact role
is exposed as one proposition: full shortcut Collatz is equivalent to
prime-start Collatz.  Any independently verified AHVRPNT/Mazur package may
supply this receiver without changing the generated finite-check spine.
-/

/-- The precise analytic receiver needed to promote prime-only convergence to
full Collatz. -/
def AHVRPNTMazurPrimeSupportReceiver27 : Prop :=
  CollatzConjecture ↔ FrontierAPrimeSupportCollatz27

/-- The receiver identifies full Collatz with successful generated batches at
every finite prime cutoff. -/
theorem collatzConjecture_iff_generatedBatchFamily_of_ahvrpntMazurReceiver27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  hReceiver.trans FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY

/-- Direct closure from the explicit receiver and the generated all-cutoff
finite-check family. -/
theorem collatzConjecture_of_ahvrpntMazurReceiver_generatedBatchFamily27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27)
    (hGenerated : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    CollatzConjecture :=
  (collatzConjecture_iff_generatedBatchFamily_of_ahvrpntMazurReceiver27
    hReceiver).2 hGenerated

/-- Public AHVRPNT/Mazur receiver formulation. -/
theorem AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_GENERATED_BATCH_FAMILY_27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  collatzConjecture_iff_generatedBatchFamily_of_ahvrpntMazurReceiver27 hReceiver

end AttackOnCollatz
