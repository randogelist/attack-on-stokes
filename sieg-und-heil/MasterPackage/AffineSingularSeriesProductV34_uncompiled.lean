import MasterPackage.AffineSingularFactorSummabilityV34_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineSingularSeriesConvergenceStage2BV34

open ChallengerDefinitions
open AffineSingularSeriesLocalFactorStage2AV34

/-!
# V34 positive affine singular-series product — UNCOMPILED

This micro-rib begins with absolute summability of `singularFactor - 1`.  It
constructs summable logarithms, an explicit positive `HasProd` witness, genuine
multipliability, and positivity of the literal singular-series value.

It imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or binary-publication claim is attached.
-/

/-- Absolute summability supplies a genuine product and a positive value. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges ∧ 0 < S.singularSeries := by
  have hnorm : Summable (fun p : ℕ => ‖S.singularFactor p - 1‖) := by
    simpa only [Real.norm_eq_abs] using
      ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE S hEligible
  have hsum : Summable (fun p : ℕ => S.singularFactor p - 1) :=
    hnorm.of_norm
  have hlog : Summable (fun p : ℕ => Real.log (S.singularFactor p)) := by
    convert Real.summable_log_one_add_of_summable hsum using 1
    funext p
    congr 1
    ring
  have hprod : HasProd S.singularFactor
      (Real.exp (∑' p : ℕ, Real.log (S.singularFactor p))) :=
    Real.hasProd_of_hasSum_log
      (singularFactor_pos S hEligible.2.2) hlog.hasSum
  refine ⟨hprod.multipliable, ?_⟩
  unfold FiniteAffineSystem.singularSeries
  rw [hprod.tprod_eq]
  exact Real.exp_pos _

/-- Every eligible affine singular series is genuinely multipliable. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges :=
  (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).1

/-- Every eligible affine singular series has strictly positive product. -/
theorem ELIGIBLE_SINGULAR_SERIES_POSITIVE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    0 < S.singularSeries :=
  (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_POSITIVE

end MasterPackage.AffineSingularSeriesConvergenceStage2BV34
