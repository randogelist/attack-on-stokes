import AttackOnCollatz.AHVRSupportCore

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# AHVRPNT / Mazur Collatz support endpoints

The endpoint theorems compose the existing one-input total-variation receiver
with explicit Mazur, scalar-rate, and support/H² providers.  They are
conditional closure theorems; no provider is admitted in this module.
-/

/-- Generic support closure once total variation has already been supplied. -/
theorem MAZUR_COLLATZ_SUPPORT_CLOSURE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hRate : CollatzRateAbsorption)
    (hTV : TotalVariationBound)
    (hSupport : statements.movingBadSupportZero) :
    OrbitMinimumCollatz :=
  orbitMinimumCollatz_of_prime_bad_support hMazur hRate hTV
    (bridge.movingToPrimeBad hSupport)

/-- AHVRPNT-facing support closure.  The literal arithmetic input is the
existing fixed-window variance premise; the package's one-input receiver
turns it into total variation. -/
theorem AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hRate : CollatzRateAbsorption)
    (hVariance : FixedWindowVarianceRate)
    (hSupport : statements.movingBadSupportZero) :
    OrbitMinimumCollatz :=
  MAZUR_COLLATZ_SUPPORT_CLOSURE statements bridge hMazur hRate
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance) hSupport

/-- Pole-share form of the same closure. -/
theorem AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hRate : CollatzRateAbsorption)
    (hVariance : FixedWindowVarianceRate)
    (hPole : statements.badPoleShareZero) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE statements bridge hMazur hRate
    hVariance (bridge.poleToMoving hPole)

/-- Moving masked two-point `H²` closure through prime-minimum purity. -/
theorem AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hRate : CollatzRateAbsorption)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : statements.maskedMovingToeplitzH2) :
    OrbitMinimumCollatz :=
  orbitMinimumCollatz_of_prime_bad_support hMazur hRate
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)
    (bridge.purityToPrimeBad (bridge.maskedH2ToPurity hH2))

/-- Exact capstone extracted from a fully supplied five-formulation
support-equivalence spine. -/
theorem AHVRPNT_COLLATZ_MASKED_H2_EQUIVALENCE
    (statements : AHVRSupportStatements)
    (spine : AHVRSupportEquivalenceSpine statements) :
    OrbitMinimumCollatz ↔ statements.maskedMovingToeplitzH2 := by
  calc
    OrbitMinimumCollatz ↔ PrimeBadSupportCofinalZero :=
      spine.collatz_iff_primeBadSupport
    _ ↔ PrimeMinimumPurity := spine.primeBadSupport_iff_purity
    _ ↔ statements.maskedMovingToeplitzH2 := spine.purity_iff_maskedH2

/-- Exact pole-share equivalence extracted from the same optional spine. -/
theorem AHVRPNT_COLLATZ_BAD_POLE_SHARE_EQUIVALENCE
    (statements : AHVRSupportStatements)
    (spine : AHVRSupportEquivalenceSpine statements) :
    OrbitMinimumCollatz ↔ statements.badPoleShareZero := by
  calc
    OrbitMinimumCollatz ↔ PrimeBadSupportCofinalZero :=
      spine.collatz_iff_primeBadSupport
    _ ↔ statements.movingBadSupportZero :=
      spine.primeBadSupport_iff_moving
    _ ↔ statements.badPoleShareZero := spine.moving_iff_pole

end AttackOnCollatz
