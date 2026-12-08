import MasterPackage.AffineSingularSeriesProductV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesConvergenceStage2BV34

/-!
# V34 Stage 2B: Euler-product convergence — UNCOMPILED FACADE

The Stage 2B proof now has two exact diagnostic ribs:

* `AffineSingularFactorSummabilityV34_uncompiled` proves absolute summability
  of `singularFactor - 1`;
* `AffineSingularSeriesProductV34_uncompiled` constructs summable logarithms,
  an explicit positive `HasProd` witness, genuine multipliability, and
  positivity of the literal singular-series value.

This facade preserves the historical module and declaration surface.  It
imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or binary-publication claim is attached.
-/

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_POSITIVE

end MasterPackage.AffineSingularSeriesConvergenceStage2BV34
