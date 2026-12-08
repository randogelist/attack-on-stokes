import MasterPackage.AffineSingularSeriesLocalFactorStage2AV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesConvergenceStage2BV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineSingularSeriesLocalFactorStage2AV34

/-!
# V34 absolute summability of affine singular-factor defects — UNCOMPILED

This micro-rib contains only the passage from the inverse-square large-prime
bound to absolute summability of `singularFactor - 1`.  It does not construct
logarithms or an infinite product.

It imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or binary-publication claim is attached.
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

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE

end MasterPackage.AffineSingularSeriesConvergenceStage2BV34
