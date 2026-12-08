import AttackOnCollatz.AHVRSupportCertificateExistence
import AttackOnCollatz.AHVRSupportPairNativeSchedule

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Analytic-to-certificate bridge

The canonical moving coalescence-mass condition closes ordinary Collatz through
the pair-defect route.  The exact certificate-existence front door can then be
used to extract proof-carrying, checked-raw, or finite-table certificate
existence.  The extraction is logical/classical; no search algorithm or runtime
bound is asserted.
-/

/-- The canonical residual two-prime estimate implies strict prime
coalescence descent. -/
theorem primeCoalescenceDescent_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    PrimeCoalescenceDescent :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).1
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

/-- The analytic residual implies existence of a canonical proof-carrying
prime-descent generator. -/
theorem nonempty_certificatePrimeDescent_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty Certificate.PrimeDescentGenerator :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CERTIFICATE_DESCENT
    hMazur hVariance).1
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

/-- The analytic residual implies existence of a canonical Boolean-checked raw
certificate stream. -/
theorem nonempty_checkedRawPrimeDescent_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    hMazur hVariance).1
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

/-- The analytic residual implies a checked finite prime-coalescence table at
every cutoff. -/
theorem allFinitePrimeTables_of_nativePairCoalescenceMassZero
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
    hMazur hVariance).1
      (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hMazur hVariance hResidual)

/-- Principal-sharp form of the checked-raw certificate extraction. -/
theorem nonempty_checkedRawPrimeDescent_of_sharp_nativeCoalescenceMassZero
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
    hSharp hBlocks hMazur).1
      (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hSharp hBlocks hMazur hResidual)

/-- Principal-sharp form of the cutoff-by-cutoff finite table extraction. -/
theorem allFinitePrimeTables_of_sharp_nativeCoalescenceMassZero
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hResidual : CollatzNativePairCoalescenceMassZero) :
    ∀ X : ℕ, Nonempty (CheckedRawPrimeCoalescenceTable X) :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
    hSharp hBlocks hMazur).1
      (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
        hSharp hBlocks hMazur hResidual)

end AttackOnCollatz
