import MasterPackage.AffineSingularSeriesConvergenceStage2V34_uncompiled
import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineFiniteLocalNormalFormV34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceStage2V34
open FiniteLocalObstruction

/-!
# V34 finite-local affine normal form — UNCOMPILED

The literal eligibility predicate for a finite affine system is equivalent to:

* nonemptiness;
* positive slopes;
* primitive coefficient pairs;
* admissibility checks only at primes at most the number of forms.

Combining that finite local obstruction theorem with the staged V34
singular-series convergence candidate rewrites the full quantitative affine
Hardy--Littlewood sector as one normalized-correlation law over a finite local
eligibility certificate. No correlation limit is proved here.

The filename is deliberately `_uncompiled`; this module carries no native
work-pass, certification, database-admission or binary-publication evidence.
-/

/-- The normalized affine-correlation law indexed by finite local certificates. -/
def FiniteLocalNormalizedCorrelationSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteEligibleCheck S →
    Tendsto
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop
      (𝓝 S.singularSeries)

/-- The Euler-product convergence law indexed by finite local certificates. -/
def FiniteLocalSingularSeriesSector : Prop :=
  ∀ S : FiniteAffineSystem, FiniteEligibleCheck S →
    S.SingularSeriesConverges

/-- Eligibility transport gives the exact normalized-correlation normal form. -/
theorem NORMALIZED_CORRELATION_IFF_FINITE_LOCAL :
    AffineNormalizedCorrelationSector ↔
      FiniteLocalNormalizedCorrelationSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).1 hEligible)

/-- V34's genuine singular-series convergence is equivalently finite-local. -/
theorem SINGULAR_SERIES_IFF_FINITE_LOCAL :
    AffineSingularSeriesSector ↔
      FiniteLocalSingularSeriesSector := by
  constructor
  · intro h S hFinite
    exact h S ((ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).2 hFinite)
  · intro h S hEligible
    exact h S ((ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).1 hEligible)

/-- Every finite local certificate has a genuinely convergent singular series. -/
theorem NATIVE_FINITE_LOCAL_SINGULAR_SERIES :
    FiniteLocalSingularSeriesSector :=
  SINGULAR_SERIES_IFF_FINITE_LOCAL.mp
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

/--
The full affine Hardy--Littlewood law has only the finite-local normalized
correlation as conjectural content once the staged V34 arithmetic source is
supplied.
-/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_LOCAL_CORRELATION :
    AffineSector ↔ FiniteLocalNormalizedCorrelationSector :=
  AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION.trans
    NORMALIZED_CORRELATION_IFF_FINITE_LOCAL

/-- Finite-local normalized correlation reconstructs literal affine tail. -/
theorem FINITE_LOCAL_CORRELATION_TO_AFFINE_TAIL
    (h : FiniteLocalNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (NORMALIZED_CORRELATION_IFF_FINITE_LOCAL.mpr h)

/-- Finite-local normalized correlation implies literal Dickson. -/
theorem FINITE_LOCAL_CORRELATION_TO_DICKSON
    (h : FiniteLocalNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (NORMALIZED_CORRELATION_IFF_FINITE_LOCAL.mpr h)

/-- Finite-local normalized correlation implies literal Twin Prime. -/
theorem FINITE_LOCAL_CORRELATION_TO_TPC
    (h : FiniteLocalNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (NORMALIZED_CORRELATION_IFF_FINITE_LOCAL.mpr h)

#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.NORMALIZED_CORRELATION_IFF_FINITE_LOCAL
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.SINGULAR_SERIES_IFF_FINITE_LOCAL
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.NATIVE_FINITE_LOCAL_SINGULAR_SERIES
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.AFFINE_HARDY_LITTLEWOOD_IFF_FINITE_LOCAL_CORRELATION
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.FINITE_LOCAL_CORRELATION_TO_AFFINE_TAIL
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.FINITE_LOCAL_CORRELATION_TO_DICKSON
#print axioms MasterPackage.AffineFiniteLocalNormalFormV34.FINITE_LOCAL_CORRELATION_TO_TPC

end MasterPackage.AffineFiniteLocalNormalFormV34
