import MasterPackage.AffineFiniteLocalNormalFormV34_uncompiled
import MasterPackage.FiniteRootCountCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineFiniteRootCountNormalFormV34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceStage2V34
open FiniteRootCountCertificateV34

/-!
# V34 finite root-count affine normal form — UNCOMPILED

The literal eligibility predicate is replaced by a finite numerical local
certificate:

* nonempty finite system;
* positive slopes;
* primitive coefficient pairs;
* `localRootCount p < p` only for primes `p ≤ number of forms`.

Combining this exact certificate with the staged V34 singular-series and
prime-power-stripping source rewrites the full affine Hardy--Littlewood sector
as one normalized-correlation law over finite root-count data.

No correlation limit is proved here.  The file remains `_uncompiled`.
-/

/-- Normalized affine correlation indexed by finite root-count certificates. -/
def FiniteRootCountNormalizedCorrelationSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteRootCountEligibleCheck S →
    Tendsto
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop
      (𝓝 S.singularSeries)

/-- Singular-series convergence indexed by finite root-count certificates. -/
def FiniteRootCountSingularSeriesSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteRootCountEligibleCheck S →
    S.SingularSeriesConverges

/-- The two finite correlation normal forms are propositionally identical. -/
theorem FINITE_LOCAL_CORRELATION_IFF_FINITE_ROOT_COUNT_CORRELATION :
    AffineFiniteLocalNormalFormV34.FiniteLocalNormalizedCorrelationSector ↔
      FiniteRootCountNormalizedCorrelationSector := by
  constructor
  · intro h S hRootCount
    exact h S
      ((FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK S).2 hRootCount)
  · intro h S hFiniteLocal
    exact h S
      ((FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK S).1 hFiniteLocal)

/-- The two finite singular-series normal forms are likewise identical. -/
theorem FINITE_LOCAL_SINGULAR_SERIES_IFF_FINITE_ROOT_COUNT_SINGULAR_SERIES :
    AffineFiniteLocalNormalFormV34.FiniteLocalSingularSeriesSector ↔
      FiniteRootCountSingularSeriesSector := by
  constructor
  · intro h S hRootCount
    exact h S
      ((FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK S).2 hRootCount)
  · intro h S hFiniteLocal
    exact h S
      ((FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK S).1 hFiniteLocal)

/-- Exact transport between ordinary and finite-root-count correlation laws. -/
theorem NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT :
    AffineNormalizedCorrelationSector ↔
      FiniteRootCountNormalizedCorrelationSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S).1 hEligible)

/-- Exact transport for genuine singular-series convergence. -/
theorem SINGULAR_SERIES_IFF_FINITE_ROOT_COUNT :
    AffineSingularSeriesSector ↔
      FiniteRootCountSingularSeriesSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S).1 hEligible)

/-- Every finite root-count certificate has a genuinely convergent series. -/
theorem NATIVE_FINITE_ROOT_COUNT_SINGULAR_SERIES :
    FiniteRootCountSingularSeriesSector :=
  SINGULAR_SERIES_IFF_FINITE_ROOT_COUNT.mp
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

/--
The affine Hardy--Littlewood law has only the finite-root-count normalized
correlation as conjectural content once the staged arithmetic is supplied.
-/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_ROOT_COUNT_CORRELATION :
    AffineSector ↔ FiniteRootCountNormalizedCorrelationSector :=
  AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION.trans
    NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT

/-- Finite-root-count correlation reconstructs literal affine tail. -/
theorem FINITE_ROOT_COUNT_CORRELATION_TO_AFFINE_TAIL
    (h : FiniteRootCountNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT.mpr h)

/-- Finite-root-count correlation implies literal Dickson. -/
theorem FINITE_ROOT_COUNT_CORRELATION_TO_DICKSON
    (h : FiniteRootCountNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT.mpr h)

/-- Finite-root-count correlation implies literal Twin Prime. -/
theorem FINITE_ROOT_COUNT_CORRELATION_TO_TPC
    (h : FiniteRootCountNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT.mpr h)

#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.FINITE_LOCAL_CORRELATION_IFF_FINITE_ROOT_COUNT_CORRELATION
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.FINITE_LOCAL_SINGULAR_SERIES_IFF_FINITE_ROOT_COUNT_SINGULAR_SERIES
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.NORMALIZED_CORRELATION_IFF_FINITE_ROOT_COUNT
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.SINGULAR_SERIES_IFF_FINITE_ROOT_COUNT
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.NATIVE_FINITE_ROOT_COUNT_SINGULAR_SERIES
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_ROOT_COUNT_CORRELATION
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.FINITE_ROOT_COUNT_CORRELATION_TO_AFFINE_TAIL
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.FINITE_ROOT_COUNT_CORRELATION_TO_DICKSON
#print axioms MasterPackage.AffineFiniteRootCountNormalFormV34.FINITE_ROOT_COUNT_CORRELATION_TO_TPC

end MasterPackage.AffineFiniteRootCountNormalFormV34
