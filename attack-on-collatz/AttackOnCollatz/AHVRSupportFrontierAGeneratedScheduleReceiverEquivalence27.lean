import AttackOnCollatz.AHVRSupportFrontierAGeneratedScheduleEquivalence27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedAHVR27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Full Collatz as nonemptiness of one generated schedule

The schedule is a concrete mathematical object carrying finite Boolean-checked
prime batches at cofinally large cutoffs.  The sole analytic input is the
one-way receiver from prime-start convergence to full Collatz.
-/

/-- The receiver identifies full Collatz with nonemptiness of the generated
schedule type. -/
theorem collatzConjecture_iff_nonemptyGeneratedPrimeSchedule27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ Nonempty FrontierAGeneratedPrimeBatchSchedule27 :=
  (collatzConjecture_iff_primeSupport_of_ahvrpntMazurReceiver27
    hReceiver).trans
      FRONTIER_A_PRIME_SUPPORT_IFF_NONEMPTY_GENERATED_SCHEDULE_27

/-- Direct formal closure from one generated schedule object and the explicit
prime-support receiver. -/
theorem collatzConjecture_of_nonemptyGeneratedPrimeSchedule27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27)
    (hSchedule : Nonempty FrontierAGeneratedPrimeBatchSchedule27) :
    CollatzConjecture :=
  (collatzConjecture_iff_nonemptyGeneratedPrimeSchedule27 hReceiver).2
    hSchedule

/-- Public schedule-nonemptiness equivalence. -/
theorem AHVRPNT_MAZUR_RECEIVER_COLLATZ_IFF_NONEMPTY_GENERATED_SCHEDULE_27
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture ↔ Nonempty FrontierAGeneratedPrimeBatchSchedule27 :=
  collatzConjecture_iff_nonemptyGeneratedPrimeSchedule27 hReceiver

end AttackOnCollatz
