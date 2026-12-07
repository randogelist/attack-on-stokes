import AttackOnCollatz.AHVRSupportFrontierAPrimeSupportEquivalence27
import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerated1000

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Minimal executable FRONTIER_A package

This entrypoint keeps the structurally merged modulo-27 witness, the explicit
predecessor-density premise, the clean Collatz receiver, the minimal prime
coalescence interface, the exact prime-support characterization, and the finite
Boolean checker layer in one import tree. It does not import the legacy
analytic AHVR capstone modules.
-/

structure FrontierAExecutableClosurePackage27 where
  frontierWitness : FrontierAUncoveredReturnExchangeWitness27
  predecessorDensity : CollatzHypothesisDischarge.ActualPredecessorDensity

namespace FrontierAExecutableClosurePackage27

/-- Conditional Collatz conclusion carried by the package. -/
theorem collatzConjecture
    (P : FrontierAExecutableClosurePackage27) : CollatzConjecture :=
  FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ
    P.frontierWitness P.predecessorDensity

/-- Every prime start reaches one. -/
theorem primeSupport
    (P : FrontierAExecutableClosurePackage27) :
    FrontierAPrimeSupportCollatz27 := by
  intro p hp
  exact P.collatzConjecture p hp.pos

/-- Minimal strict prime-coalescence conclusion carried by the package. -/
theorem primeCoalescenceDescent
    (P : FrontierAExecutableClosurePackage27) :
    FrontierAPrimeCoalescenceDescent27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_COALESCENCE_DESCENT.mp P.primeSupport

/-- Formal all-cutoff finite-witness closure carried by the package. -/
theorem checkedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_CHECKED_BATCH_FAMILY.mp P.primeSupport

/-- The package simultaneously carries the global conclusion and the exact
all-cutoff finite prime certificate family. -/
theorem collatz_and_checkedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    CollatzConjecture ∧ FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  ⟨P.collatzConjecture, P.checkedPrimeBatchFamily⟩

end FrontierAExecutableClosurePackage27

/-- Independent concrete checker evidence through cutoff 1000. -/
theorem NONEMPTY_CHECKED_FRONTIER_A_PRIME_BATCH_1000 :
    ∃ batch : FrontierARawPrimeCoalescenceBatch27 1000,
      batch.check = true :=
  ⟨frontierAGeneratedPrimeCoalescenceBatch1000,
    frontierAGeneratedPrimeCoalescenceBatch1000_check⟩

end AttackOnCollatz
