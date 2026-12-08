import MasterPackage.AffineNativeStrippingStage2CV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesConvergenceStage2V34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31
open AffinePrimitiveLocalArithmeticV34
open AffineSingularSeriesLocalFactorStage2AV34
open AffineSingularSeriesConvergenceStage2BV34
open AffineNativeStrippingStage2CV34

/-!
# V34 aggregate Stage 2 — UNCOMPILED

Compatibility facade over the dependency-separated Stage-2 micro-ribs:

* Stage 2A: local-factor positivity and inverse-square defect;
* Stage 2B: absolute summability and genuine positive Euler product;
* Stage 2C: construction of the affine singular-series and stripping providers.

The facade preserves the historical theorem names used by upper source-only
modules.  No native work-pass or certification claim is attached.
-/

theorem one_sub_pow_ge_linear
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k :=
  AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_ge_linear
    t ht0 ht1 k

theorem singularFactor_le_one_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.singularFactor p ≤ 1 :=
  AffineSingularSeriesLocalFactorStage2AV34.singularFactor_le_one_of_large_prime
    S hEligible p hp hLarge

theorem singularFactor_abs_defect_of_large
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    |S.singularFactor p - 1| ≤
      ((S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card) /
        (p : ℝ) ^ 2 :=
  AffineSingularSeriesLocalFactorStage2AV34.singularFactor_abs_defect_of_large
    S hEligible p hLarge

theorem ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    Summable (fun p : ℕ => |S.singularFactor p - 1|) :=
  AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
    S hEligible

theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges :=
  AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES
    S hEligible

theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges ∧ 0 < S.singularSeries :=
  AffineSingularSeriesConvergenceStage2BV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
    S hEligible

theorem NATIVE_AFFINE_SINGULAR_SERIES_SECTOR :
    AffineSingularSeriesSector :=
  AffineNativeStrippingStage2CV34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

theorem NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE :
    AffinePrimePowerStrippingProvider :=
  AffineNativeStrippingStage2CV34.NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

theorem NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (h : AffineNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h

theorem AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION :
    AffineSector ↔ AffineNormalizedCorrelationSector :=
  AffineNativeStrippingStage2CV34.AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION

theorem NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (h : AffineNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_DICKSON h

theorem NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (h : AffineNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_TPC h

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.one_sub_pow_ge_linear
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.singularFactor_le_one_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.singularFactor_abs_defect_of_large
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.ELIGIBLE_SINGULAR_SERIES_CONVERGES
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.NORMALIZED_AFFINE_CORRELATION_TO_TPC

end MasterPackage.AffineSingularSeriesConvergenceStage2V34
