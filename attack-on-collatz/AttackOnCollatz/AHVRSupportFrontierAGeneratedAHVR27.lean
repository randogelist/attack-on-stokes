import AttackOnCollatz.AHVRSupportFrontierAGeneratedFamily27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Explicit AHVRPNT/Mazur receiver for generated prime checks

The broad legacy analytic import tree is deliberately absent. Its exact
nontrivial role is exposed as one implication: prime-start convergence implies
full shortcut Collatz. The reverse implication is proved arithmetically here.
-/

/-- The precise analytic receiver needed to promote prime-only convergence to
full Collatz. -/
def AHVRPNTMazurPrimeSupportReceiver27 : Prop :=
  FrontierAPrimeSupportCollatz27 → CollatzConjecture

/-- Full Collatz always implies convergence of every prime start. -/
theorem frontierAPrimeSupportCollatz27_of_collatzConjecture
    (hCollatz : CollatzConjecture) : FrontierAPrimeSupportCollatz27 := by
  intro p hp
  exact hCollatz p hp.pos

/-- The one-way receiver completes the exact full/prime equivalence. -/
theorem collatzConjecture_iff_primeSupport_of_ahvrpntMazurReceiver27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ FrontierAPrimeSupportCollatz27 :=
  ⟨frontierAPrimeSupportCollatz27_of_collatzConjecture, hReceiver⟩

/-- The receiver identifies full Collatz with successful generated batches at
every finite prime cutoff. -/
theorem collatzConjecture_iff_generatedBatchFamily_of_ahvrpntMazurReceiver27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  (collatzConjecture_iff_primeSupport_of_ahvrpntMazurReceiver27 hReceiver).trans
    FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY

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
