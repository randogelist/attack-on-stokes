import MasterPackage.ReducedCanonicalGPMasterV30

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffinePrimePowerStrippingV31

open LanglandsAssembly
open ChallengerDefinitions
open ArithmeticSpecialisations
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineTailSectorGPRib
open AffineCorrelationSectorGPRib
open OnePointSectorGPRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV29
open AffineTailTwinReductionV30
open ReducedCanonicalGPMasterV30

/-!
# Affine prime-power stripping bridge V31

The affine-correlation coordinate uses products of von Mangoldt weights.  A
positive weighted affine tail can therefore be supported by prime powers rather
than simultaneous prime values.  This module isolates that exact obstruction.

For one finite window `[R,X]`, the weighted mass is partitioned into:

* mass on actual simultaneous-prime points;
* complementary prime-power contamination.

If the contamination is strictly smaller than the full weighted tail mass,
then the window contains an actual simultaneous-prime point.  The remaining
analytic provider is stated as this domination conclusion derived from the
literal normalized-correlation limit.  No unconditional stripping estimate is
asserted here.
-/

/-- Full von-Mangoldt mass in one finite affine tail window. -/
noncomputable def affineTailWeightedMass
    (S : FiniteAffineSystem) (R X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc R X, S.mangoldtProduct n

/-- Weighted mass supported on actual simultaneous-prime points. -/
noncomputable def affinePrimePatternMass
    (S : FiniteAffineSystem) (R X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc R X,
    if S.PrimePatternAt n then S.mangoldtProduct n else 0

/-- Complementary mass, including every non-prime prime-power contribution. -/
noncomputable def affinePrimePowerContamination
    (S : FiniteAffineSystem) (R X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc R X,
    if S.PrimePatternAt n then 0 else S.mangoldtProduct n

/-- Exact finite partition of the weighted affine tail mass. -/
theorem affineTailWeightedMass_decomposition
    (S : FiniteAffineSystem) (R X : ℕ) :
    affineTailWeightedMass S R X =
      affinePrimePatternMass S R X +
        affinePrimePowerContamination S R X := by
  classical
  unfold affineTailWeightedMass
  unfold affinePrimePatternMass
  unfold affinePrimePowerContamination
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases hPrime : S.PrimePatternAt n <;> simp [hPrime]

/--
Strict domination of contamination by the full weighted tail forces one actual
simultaneous-prime point in the same window.
-/
theorem PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW
    (S : FiniteAffineSystem) (R X : ℕ)
    (hdom :
      affinePrimePowerContamination S R X <
        affineTailWeightedMass S R X) :
    AffinePatternInWindow S R X := by
  classical
  have hdecomp := affineTailWeightedMass_decomposition S R X
  have hPrimeMass : 0 < affinePrimePatternMass S R X := by
    linarith
  by_contra hNoPattern
  have hzero : affinePrimePatternMass S R X = 0 := by
    unfold affinePrimePatternMass
    apply Finset.sum_eq_zero
    intro n hn
    have hBounds := Finset.mem_Icc.mp hn
    have hnprime : ¬ S.PrimePatternAt n := by
      intro hPrime
      exact hNoPattern ⟨n, hBounds.1, hBounds.2, hPrime⟩
    simp [hnprime]
  linarith

/-- Domination gives a positive literal finite-window prime-pattern count. -/
theorem PRIME_POWER_DOMINATION_TO_POSITIVE_COUNT
    (S : FiniteAffineSystem) (R X : ℕ)
    (hdom :
      affinePrimePowerContamination S R X <
        affineTailWeightedMass S R X) :
    0 < affineTailPrimePatternCount S R X := by
  classical
  obtain ⟨n, hRn, hnX, hPrime⟩ :=
    PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW S R X hdom
  unfold affineTailPrimePatternCount
  apply Finset.card_pos.mpr
  exact ⟨n, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hRn, hnX⟩, hPrime⟩⟩

/--
The precise missing analytic provider.  For every eligible affine system, its
literal normalized correlation limit must eventually yield a finite tail in
which non-prime prime-power contamination is strictly dominated by the full
von-Mangoldt mass.
-/
structure AffinePrimePowerStrippingProvider : Prop where
  dominated_tail :
    ∀ (S : FiniteAffineSystem), S.Eligible →
      Tendsto
        (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
        atTop
        (𝓝 S.singularSeries) →
      ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧
        affinePrimePowerContamination S R X <
          affineTailWeightedMass S R X

/-- Normalized affine correlation plus the stripping provider gives affine tail. -/
theorem AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    (hCorrelation : AffineNormalizedCorrelationSector)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    AffineTailPrimeCountPositiveSector := by
  intro S hEligible R
  obtain ⟨X, hRX, hdom⟩ :=
    STRIPPING.dominated_tail
      S hEligible (hCorrelation S hEligible) R
  exact ⟨X, hRX,
    PRIME_POWER_DOMINATION_TO_POSITIVE_COUNT S R X hdom⟩

/--
In the canonical provider-defined moment tower, the affine-correlation GP
coordinate reconstructs the affine-tail GP coordinate once the explicit
prime-power stripping provider is supplied.
-/
theorem CANONICAL_AFFINE_CORRELATION_GP_TO_AFFINE_TAIL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (hCorrelationGP :
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (canonicalAllSectorHausdorffData U AX PROVIDERS))
        .affineCorrelation) :
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX PROVIDERS))
      .affineTail := by
  have hCorrelationSector :
      AHVRSectorStatementMinimal U AX .affineCorrelation := by
    apply
      (PROVIDERS.toPointwise AX zeroBackgroundHausdorffData
        .affineCorrelation).mpr
    simpa [
      canonicalAllSectorHausdorffData,
      allSectorHausdorffData
    ] using hCorrelationGP
  change AffineSector at hCorrelationSector
  have hNormalized : AffineNormalizedCorrelationSector :=
    (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp
      hCorrelationSector).2
  have hTailSectorRaw : AffineTailPrimeCountPositiveSector :=
    AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
      hNormalized STRIPPING
  have hTailSector :
      AHVRSectorStatementMinimal U AX .affineTail := by
    change AffineTailPrimeCountPositiveSector
    exact hTailSectorRaw
  have hTailGP :=
    (PROVIDERS.toPointwise AX zeroBackgroundHausdorffData
      .affineTail).mp hTailSector
  simpa [
    canonicalAllSectorHausdorffData,
    allSectorHausdorffData
  ] using hTailGP

#print axioms MasterPackage.AffinePrimePowerStrippingV31.affineTailWeightedMass_decomposition
#print axioms MasterPackage.AffinePrimePowerStrippingV31.PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW
#print axioms MasterPackage.AffinePrimePowerStrippingV31.PRIME_POWER_DOMINATION_TO_POSITIVE_COUNT
#print axioms MasterPackage.AffinePrimePowerStrippingV31.AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
#print axioms MasterPackage.AffinePrimePowerStrippingV31.CANONICAL_AFFINE_CORRELATION_GP_TO_AFFINE_TAIL_GP

end MasterPackage.AffinePrimePowerStrippingV31
