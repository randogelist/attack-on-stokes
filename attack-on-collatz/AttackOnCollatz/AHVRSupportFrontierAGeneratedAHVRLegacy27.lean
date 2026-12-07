import AttackOnCollatz.AHVRSupportFrontierAGeneratedAHVR27
import AttackOnCollatz.AHVRSupportPrimeDescent

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Legacy analytic adapter for the explicit prime-support receiver

This module alone imports the broad historical AHVR/Langlands tree. The
minimal generated-check spine does not depend on it. Once that historical tree
is native-clean, the theorem below discharges the explicit receiver from its
published Mazur-density and fixed-window variance inputs.
-/

/-- Root prime reachability agrees with the legacy orbit-minimum prime support
predicate. -/
theorem frontierAPrimeSupportCollatz27_iff_legacyPrimeSupportCollatz :
    FrontierAPrimeSupportCollatz27 ↔ PrimeSupportCollatz := by
  constructor
  · intro hPrime p hp
    exact (orbitMinimum_eq_one_iff_reaches_one hp.pos).2 (hPrime p hp)
  · intro hPrime p hp
    exact (orbitMinimum_eq_one_iff_reaches_one hp.pos).1 (hPrime p hp)

/-- Legacy AHVRPNT/Mazur inputs discharge the isolated one-way receiver. -/
theorem ahvrpntMazurPrimeSupportReceiver27_of_legacy
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    AHVRPNTMazurPrimeSupportReceiver27 := by
  unfold AHVRPNTMazurPrimeSupportReceiver27
  intro hRootPrime
  have hLegacyPrime : PrimeSupportCollatz :=
    frontierAPrimeSupportCollatz27_iff_legacyPrimeSupportCollatz.mp hRootPrime
  have hPublished : PublishedOrdinaryCollatz :=
    (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
      hMazur hVariance).2 hLegacyPrime
  exact collatzConjecture_iff_publishedOrdinaryCollatz.mpr hPublished

end AttackOnCollatz
