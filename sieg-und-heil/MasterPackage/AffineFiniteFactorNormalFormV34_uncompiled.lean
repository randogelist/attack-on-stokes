import MasterPackage.AffineFiniteRootCountNormalFormV34_uncompiled
import MasterPackage.GlobalLocalFactorCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineFiniteFactorNormalFormV34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceStage2V34
open FiniteLocalFactorCertificateV34
open FiniteRootCountCertificateV34
open GlobalLocalFactorCertificateV34
open AffineFiniteRootCountNormalFormV34

/-!
# V34 finite-factor affine normal form — UNCOMPILED

The local admissibility certificate is now expressed entirely through:

* nonemptiness and positive slopes;
* primitive affine coefficient pairs;
* strict positivity of the finitely many local singular factors at primes
  `p ≤ number of forms`.

This produces an exact finite Euler-factor indexing of the normalized affine
correlation law.  No correlation limit is proved here.  The file remains
source-only pending an exact native audit.
-/

/-- Normalized affine correlation indexed by finite positive-factor certificates. -/
def FiniteFactorNormalizedCorrelationSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteFactorEligibleCheck S →
    Tendsto
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop
      (𝓝 S.singularSeries)

/-- Singular-series convergence indexed by finite positive-factor certificates. -/
def FiniteFactorSingularSeriesSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteFactorEligibleCheck S →
    S.SingularSeriesConverges

/-- Root-count and positive-factor correlation indexings are identical. -/
theorem FINITE_ROOT_COUNT_CORRELATION_IFF_FINITE_FACTOR_CORRELATION :
    FiniteRootCountNormalizedCorrelationSector ↔
      FiniteFactorNormalizedCorrelationSector := by
  constructor
  · intro h S hFactor
    exact h S
      ((FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK S).2 hFactor)
  · intro h S hRoot
    exact h S
      ((FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK S).1 hRoot)

/-- The singular-series indexings are identical as well. -/
theorem FINITE_ROOT_COUNT_SERIES_IFF_FINITE_FACTOR_SERIES :
    FiniteRootCountSingularSeriesSector ↔
      FiniteFactorSingularSeriesSector := by
  constructor
  · intro h S hFactor
    exact h S
      ((FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK S).2 hFactor)
  · intro h S hRoot
    exact h S
      ((FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK S).1 hRoot)

/-- Ordinary normalized correlation is exactly the finite-factor law. -/
theorem NORMALIZED_CORRELATION_IFF_FINITE_FACTOR :
    AffineNormalizedCorrelationSector ↔
      FiniteFactorNormalizedCorrelationSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_FACTOR_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_FACTOR_CHECK S).1 hEligible)

/-- Genuine singular-series convergence is exactly its finite-factor indexing. -/
theorem SINGULAR_SERIES_IFF_FINITE_FACTOR :
    AffineSingularSeriesSector ↔ FiniteFactorSingularSeriesSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_FACTOR_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_FACTOR_CHECK S).1 hEligible)

/-- Every finite positive-factor certificate has a genuinely convergent series. -/
theorem NATIVE_FINITE_FACTOR_SINGULAR_SERIES :
    FiniteFactorSingularSeriesSector :=
  SINGULAR_SERIES_IFF_FINITE_FACTOR.mp
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

/--
The affine Hardy--Littlewood law has only finite-factor normalized correlation
as conjectural content once the staged arithmetic is supplied.
-/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_FACTOR_CORRELATION :
    AffineSector ↔ FiniteFactorNormalizedCorrelationSector :=
  AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION.trans
    NORMALIZED_CORRELATION_IFF_FINITE_FACTOR

/-- Finite-factor correlation reconstructs literal affine tail. -/
theorem FINITE_FACTOR_CORRELATION_TO_AFFINE_TAIL
    (h : FiniteFactorNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (NORMALIZED_CORRELATION_IFF_FINITE_FACTOR.mpr h)

/-- Finite-factor correlation implies literal Dickson. -/
theorem FINITE_FACTOR_CORRELATION_TO_DICKSON
    (h : FiniteFactorNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (NORMALIZED_CORRELATION_IFF_FINITE_FACTOR.mpr h)

/-- Finite-factor correlation implies literal Twin Prime. -/
theorem FINITE_FACTOR_CORRELATION_TO_TPC
    (h : FiniteFactorNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (NORMALIZED_CORRELATION_IFF_FINITE_FACTOR.mpr h)

#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.FINITE_ROOT_COUNT_CORRELATION_IFF_FINITE_FACTOR_CORRELATION
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.FINITE_ROOT_COUNT_SERIES_IFF_FINITE_FACTOR_SERIES
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.NORMALIZED_CORRELATION_IFF_FINITE_FACTOR
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.SINGULAR_SERIES_IFF_FINITE_FACTOR
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.NATIVE_FINITE_FACTOR_SINGULAR_SERIES
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_FACTOR_CORRELATION
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.FINITE_FACTOR_CORRELATION_TO_AFFINE_TAIL
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.FINITE_FACTOR_CORRELATION_TO_DICKSON
#print axioms MasterPackage.AffineFiniteFactorNormalFormV34.FINITE_FACTOR_CORRELATION_TO_TPC

end MasterPackage.AffineFiniteFactorNormalFormV34
