import MasterPackage.AffineSingularSeriesLocalFactorStage2AV34_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineSingularSeriesConvergenceStage2BV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineSingularSeriesLocalFactorStage2AV34

/-!
# V34 Stage 2B: Euler-product convergence — UNCOMPILED

The inverse-square local-factor estimate from Stage 2A implies absolute
summability of `singularFactor - 1`.  Positivity of every local factor then
turns the summable logarithm into a genuine positive infinite product.

This module imports neither V32 nor V33.
-/

/-- Every eligible affine singular-factor sequence differs summably from one. -/
theorem ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    Summable (fun p : ℕ => |S.singularFactor p - 1|) := by
  let N := affineEnvelopeCoefficientV34 S ^ 2 + 1
  let D : ℝ := (S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card
  have hmajor : Summable (fun p : ℕ => D / (p : ℝ) ^ 2) := by
    have h : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using h.mul_left D
  refine (_root_.summable_nat_add_iff N).1 ?_
  exact ((_root_.summable_nat_add_iff N).2 hmajor).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun p => by
      have hN : affineEnvelopeCoefficientV34 S ^ 2 < p + N := by
        dsimp [N]
        omega
      exact singularFactor_abs_defect_of_large S hEligible (p + N) hN)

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

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_POSITIVE

end MasterPackage.AffineSingularSeriesConvergenceStage2BV34
