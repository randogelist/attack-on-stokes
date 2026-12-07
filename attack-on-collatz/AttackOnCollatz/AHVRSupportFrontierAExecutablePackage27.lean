import AttackOnCollatz.AHVRSupportFrontierAPrimeSupportEquivalence27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Minimal executable FRONTIER_A formal-closure package

This entrypoint keeps the structurally merged modulo-27 witness, the explicit
predecessor-density premise, the clean Collatz receiver, the minimal prime
coalescence interface, the exact prime-support characterization, and the finite
Boolean checker family in one import tree. Concrete cutoff computations are
kept in separate modules so they cannot be confused with the conditional
global closure.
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
  Iff.mp FRONTIER_A_PRIME_SUPPORT_IFF_COALESCENCE_DESCENT P.primeSupport

/-- Formal all-cutoff finite-witness closure carried by the package. -/
theorem checkedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  Iff.mp FRONTIER_A_PRIME_SUPPORT_IFF_CHECKED_BATCH_FAMILY P.primeSupport

/-- The package simultaneously carries the global conclusion and the exact
all-cutoff finite prime certificate family. -/
theorem collatz_and_checkedPrimeBatchFamily
    (P : FrontierAExecutableClosurePackage27) :
    CollatzConjecture ∧ FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  ⟨P.collatzConjecture, P.checkedPrimeBatchFamily⟩

end FrontierAExecutableClosurePackage27

end AttackOnCollatz
