import AttackOnCollatz.AHVRSupportFrontierAExecutablePackage27
import AttackOnCollatz.AHVRSupportFrontierAGeneratedFamily27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Generated finite-checker receiver for the executable FRONTIER_A package

The package's global Collatz conclusion is not replaced by finite computation.
Rather, its prime-support consequence is translated exactly into the statement
that the fixed-`2` generator admits a successful finite fuel at every cutoff.
-/

namespace FrontierAExecutableClosurePackage27

/-- The structurally merged package supplies successful generated prime batches
at every finite cutoff. -/
theorem generatedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  Iff.mp FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY P.primeSupport

/-- The package simultaneously carries full Collatz and the exact generated
all-cutoff finite checker family. -/
theorem collatz_and_generatedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    CollatzConjecture ∧ FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  ⟨P.collatzConjecture, P.generatedPrimeBatchFamily⟩

end FrontierAExecutableClosurePackage27

/-- Public generated-family endpoint of the executable closure package. -/
theorem FRONTIER_A_EXECUTABLE_PACKAGE_IMPLIES_GENERATED_PRIME_BATCH_FAMILY
    (P : FrontierAExecutableClosurePackage27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  P.generatedPrimeBatchFamily

end AttackOnCollatz
