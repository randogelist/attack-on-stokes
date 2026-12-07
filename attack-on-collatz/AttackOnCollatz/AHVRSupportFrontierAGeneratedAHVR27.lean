import AttackOnCollatz.AHVRSupportFrontierAGeneratedFamily27
import AttackOnCollatz.AHVRSupportPrimeDescent

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# AHVRPNT receiver for the generated prime checker family

The minimal root-iterator prime-support predicate and the legacy orbit-minimum
prime-support predicate are pointwise identical.  Consequently the existing
AHVRPNT/Mazur prime-support equivalence can consume the fixed-`2` generated
Boolean batch family directly.
-/

/-- Root reachability of every prime is exactly the legacy orbit-minimum prime
support statement. -/
theorem frontierAPrimeSupportCollatz27_iff_primeSupportCollatz :
    FrontierAPrimeSupportCollatz27 ↔ PrimeSupportCollatz := by
  constructor
  · intro hPrime p hp
    exact (orbitMinimum_eq_one_iff_reaches_one hp.pos).2 (hPrime p hp)
  · intro hPrime p hp
    exact (orbitMinimum_eq_one_iff_reaches_one hp.pos).1 (hPrime p hp)

/-- Legacy prime support is exactly successful generated batches at every
finite cutoff. -/
theorem PRIME_SUPPORT_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY :
    PrimeSupportCollatz ↔ FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  frontierAPrimeSupportCollatz27_iff_primeSupportCollatz.symm.trans
    FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY

/-- AHVRPNT/Mazur characterization of full ordinary Collatz by the fixed-`2`
generated finite checker at every cutoff. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hMazur hVariance).trans
      PRIME_SUPPORT_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY

/-- Direct AHVRPNT/Mazur closure from successful generated finite batches at
all cutoffs. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_GENERATED_FRONTIER_A_BATCH_FAMILY
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hGenerated : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY
    hMazur hVariance).2 hGenerated

end AttackOnCollatz
