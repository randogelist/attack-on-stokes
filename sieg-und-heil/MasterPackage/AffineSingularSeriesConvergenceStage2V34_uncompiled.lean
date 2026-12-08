import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled
import MasterPackage.AffineCorrelationSectorGPRib
import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineSingularSeriesConvergenceStage2V34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffinePrimePowerNativeBoundV32
open AffinePrimePowerStrippingV31
open AffineSingularSeriesPositivityV33
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34
open AffineRootCountLocalArithmeticV34
open AffineTailTwinReductionV30

/-!
# V34 singular-series convergence stage — UNCOMPILED

This second staged module begins only after the dependency-isolated finite
local-root theorem.  It proves the summable inverse-square defect, genuine
multipliability and positivity of every eligible affine singular series, and
then reconstructs the former affine-series provider.

V32/V33 are imported here only for the already-separated contamination and
lower-defect lemmas.  The primitive/root/cardinality stages themselves no
longer depend on them.  The file remains `_uncompiled`; no native evidence is
attached.
-/

/-- Bernoulli lower bound for the denominator. -/
theorem one_sub_pow_ge_linear
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have h : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        nlinarith only [h]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)

/-- Beyond the finite head, the local factor has no positive deviation. -/
theorem singularFactor_le_one_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.singularFactor p ≤ 1 := by
  unfold FiniteAffineSystem.singularFactor
  rw [if_pos hp,
    localRootCount_eq_card_of_large_prime S hEligible p hp hLarge]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have ht1 : 1 / (p : ℝ) < 1 :=
    (div_lt_iff₀ hp0).2 (by linarith)
  have hb : 0 < (1 - 1 / (p : ℝ)) ^ S.forms.card :=
    pow_pos (sub_pos.mpr ht1) _
  apply (div_le_iff₀ hb).2
  have h := one_sub_pow_ge_linear
    (1 / (p : ℝ)) ht0 ht1.le S.forms.card
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- Absolute local-factor deviation is bounded by an inverse-square tail. -/
theorem singularFactor_abs_defect_of_large
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    |S.singularFactor p - 1| ≤
      ((S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card) /
        (p : ℝ) ^ 2 := by
  by_cases hp : p.Prime
  · have hle := singularFactor_le_one_of_large_prime
      S hEligible p hp hLarge
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact singularFactor_lower_defect_bound S hEligible.2.2 p
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp,
      sub_self, abs_zero]
    positivity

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
  apply (_root_.summable_nat_add_iff N).1
  exact ((_root_.summable_nat_add_iff N).2 hmajor).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun p => by
      have hN : affineEnvelopeCoefficientV34 S ^ 2 < p + N := by
        dsimp [N]
        omega
      exact singularFactor_abs_defect_of_large S hEligible (p + N) hN)

/-- Every eligible affine singular series is genuinely multipliable. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges := by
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
  exact Real.multipliable_of_summable_log
    (singularFactor_pos S hEligible.2.2) hlog

/-- The genuine product is convergent and strictly positive. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges ∧ 0 < S.singularSeries := by
  have h := ELIGIBLE_SINGULAR_SERIES_CONVERGES S hEligible
  exact ⟨h,
    ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
      S hEligible.2.2 h⟩

/-- The formerly explicit affine singular-series provider is theoremic. -/
theorem NATIVE_AFFINE_SINGULAR_SERIES_SECTOR :
    AffineSingularSeriesSector :=
  ELIGIBLE_SINGULAR_SERIES_CONVERGES

/-- Genuine convergence and positivity construct V31's stripping provider. -/
theorem NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE :
    AffinePrimePowerStrippingProvider :=
  NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES
    (fun S hEligible =>
      (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2)

/-- Normalized affine correlation reconstructs the literal affine-tail law. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (h : AffineNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    h NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

/-- The affine sector's only remaining conjectural content is correlation. -/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION :
    AffineSector ↔ AffineNormalizedCorrelationSector :=
  ⟨fun h => (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp h).2,
    fun h => AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
      ⟨NATIVE_AFFINE_SINGULAR_SERIES_SECTOR, h⟩⟩

/-- Normalized affine correlation implies literal Dickson. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (h : AffineNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

/-- Normalized affine correlation implies literal Twin Prime. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (h : AffineNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  AFFINE_TAIL_TO_TWIN_PRIME
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

#print axioms MasterPackage.AffineSingularSeriesConvergenceStage2V34.one_sub_pow_ge_linear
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