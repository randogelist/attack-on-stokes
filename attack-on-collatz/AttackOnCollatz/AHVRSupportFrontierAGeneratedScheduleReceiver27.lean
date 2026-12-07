import AttackOnCollatz.AHVRSupportFrontierAGeneratedSchedule27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedAHVR27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Explicit analytic receiver for a generated prime schedule

The schedule itself is purely finite and arithmetic.  This leaf adds only the
one-way AHVRPNT/Mazur prime-support receiver needed to promote its prime-start
conclusion to full Collatz.
-/

namespace FrontierAGeneratedPrimeBatchSchedule27

/-- A cofinal generated schedule plus the explicit prime-support receiver proves
full shortcut Collatz. -/
theorem collatzConjecture
    (S : FrontierAGeneratedPrimeBatchSchedule27)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture :=
  hReceiver S.primeSupport

end FrontierAGeneratedPrimeBatchSchedule27

/-- Public schedule receiver endpoint. -/
theorem AHVRPNT_MAZUR_RECEIVER_COLLATZ_OF_COFINAL_GENERATED_PRIME_SCHEDULE_27
    (S : FrontierAGeneratedPrimeBatchSchedule27)
    (hReceiver : AHVRPNTMazurPrimeSupportReceiver27) :
    CollatzConjecture :=
  S.collatzConjecture hReceiver

end AttackOnCollatz
