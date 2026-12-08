import AttackOnCollatz.AHVRSupportFrontierAGeneratedFamily27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedSchedule27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Minimal public generated prime-check core

This root contains only the finite generated checker, its all-cutoff family,
and the cofinal schedule interface.  It has no dependency on the historical
AHVR/Langlands aggregate tree.
-/

/-- Prime-start Collatz is exactly successful fixed-`2` generated batches at
every finite prime cutoff. -/
theorem GENERATED_PRIME_BATCH_FAMILY_27_IFF_PRIME_SUPPORT :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 ↔
      FrontierAPrimeSupportCollatz27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY.symm

/-- One cofinal generated schedule proves prime-start Collatz. -/
theorem GENERATED_PRIME_BATCH_SCHEDULE_27_IMPLIES_PRIME_SUPPORT
    (S : FrontierAGeneratedPrimeBatchSchedule27) :
    FrontierAPrimeSupportCollatz27 :=
  S.primeSupport

/-- Full shortcut Collatz supplies the generated all-cutoff family. -/
theorem COLLATZ_IMPLIES_GENERATED_PRIME_BATCH_FAMILY_27
    (hCollatz : CollatzConjecture) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  generatedPrimeBatchFamily27_of_collatzConjecture hCollatz

end AttackOnCollatz
