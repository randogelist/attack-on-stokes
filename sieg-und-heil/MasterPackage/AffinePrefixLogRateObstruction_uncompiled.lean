import MasterPackage.AffinePrefixJumpObstruction_uncompiled
import MasterPackage.WeilLogarithmicGapEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffinePrefixLogRateObstruction_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineFiniteWindowError_uncompiled
open AffinePrimePowerNativeBoundV32
open AffinePrefixJumpObstruction_uncompiled
open AffineLocalLogMargin_uncompiled
open LogarithmicWindowReceiver_uncompiled
open RelativePrimePatternGaps_uncompiled
open LiteralPairGramV35
open WeilTwoPointGramV36
open WeilQuantitativeWindowEdges_uncompiled
open AffineSingularSeriesConvergenceV34
open AffineSingularSeriesPositivityV33
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. Turn the finite jump lower envelope into a genuine
obstruction for any integer logarithmic exponent m < card S.forms.
A positive prefix target implies cofinal actual patterns using V32;
thus the no-go statement does not assume Dickson or TPC. -/

theorem AFFINE_LOG_RATE_TO_NORMALIZED_CORRELATION
    (S : FiniteAffineSystem) (σ : ℝ) (m : ℕ)
    (h : AffinePrefixLogRate S σ m) :
    Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ)) atTop (𝓝 σ) := by
  obtain ⟨E, hE, K, hK⟩ := h
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨J, hJ⟩ := logGauge_sublinear m (2 * E / ε) (by positivity)
  refine ⟨max K (max J 1), ?_⟩
  intro X hX
  have hKX : K ≤ X := by omega
  have hJX : J ≤ X := by omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have he := hK X hKX
  have hb := mul_le_mul_of_nonneg_left (hJ X hJX) (show 0 ≤ ε / 2 by positivity)
  have hb' : E * logGauge m X ≤ ε / 2 * (X : ℝ) := by
    have hCancel : ε / 2 * (2 * E / ε) = E := by
      field_simp [hε.ne'] <;> ring
    rw [← mul_assoc, hCancel] at hb
    exact hb
  have hErr : affinePrefixError S σ X ≤ ε / 2 * (X : ℝ) := he.trans hb'
  have heq : S.weightedCorrelation X / (X : ℝ) - σ =
      (S.weightedCorrelation X - σ * (X : ℝ)) / (X : ℝ) := by
    field_simp [hx.ne'] <;> ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hx]
  change affinePrefixError S σ X / (X : ℝ) < ε
  exact ((div_le_iff₀ hx).mpr hErr).trans_lt (by linarith)

theorem logGauge_le_logPower (m X : ℕ) (hX : 1 ≤ Real.log (X : ℝ)) :
    logGauge m X ≤ (1 + (2 : ℝ) ^ m) * (Real.log (X : ℝ)) ^ m := by
  have hpow : 1 ≤ (Real.log (X : ℝ)) ^ m := by
    simpa using (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hX m)
  unfold logGauge
  rw [mul_pow]
  nlinarith only [hpow]

/-- A natural cutoff where log X is larger than a prescribed real constant. -/
theorem exists_log_cutoff_gt (a : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ X : ℕ, K ≤ X → a < Real.log (X : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp a)
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro X hX
  have hNx : (N : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((le_max_right 2 N).trans hX)
  have hx : Real.exp a < (X : ℝ) := hN.trans_le hNx
  have h := Real.log_lt_log (Real.exp_pos a) hx
  simpa only [Real.log_exp] using h

/-- Cofinal genuine prime patterns rule out a logarithmic error
exponent strictly below the number of forms. -/
theorem COFINAL_PATTERNS_EXCLUDE_SUBORDER_LOG_RATE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ : ℝ) (m : ℕ) (hm : m < S.forms.card)
    (hC : CofinalHits S.PrimePatternAt) :
    ¬ AffinePrefixLogRate S σ m := by
  rintro ⟨E, hE, K, hK⟩
  let T : ℝ := E * (1 + (2 : ℝ) ^ m) * (1 + (2 : ℝ) ^ m)
  let A : ℝ := |σ| + T
  obtain ⟨J, hJ2, hJ⟩ := exists_log_cutoff_gt (max 1 A)
  obtain ⟨X, hX, hX1, hJump⟩ :=
    COFINAL_PATTERNS_FORCE_COFINAL_PREFIX_ERROR S hSlopes σ hC (max K J)
  have hKX : K ≤ X := (le_max_left K J).trans hX
  have hJX : J ≤ X := (le_max_right K J).trans hX
  have hX2 : 2 ≤ X := hJ2.trans hJX
  let l := Real.log (X : ℝ)
  have hl1 : 1 ≤ l := (le_max_left 1 A).trans (hJ X hJX).le
  have hlA : A < l := (le_max_right 1 A).trans_lt (hJ X hJX)
  have hlm : 1 ≤ l ^ m := by
    simpa using (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hl1 m)
  have hlm0 : 0 < l ^ m := by linarith
  have hg1 := logGauge_le_logPower m X hl1
  have hg2 := logGauge_dyadic_le m X (X + 1) hX2 (Nat.le_succ X) (by omega)
  have he1 := hK X hKX
  have he2 := hK (X + 1) (hKX.trans (Nat.le_succ X))
  have hErr : affinePrefixError S σ X + affinePrefixError S σ (X + 1) ≤
      T * l ^ m := by
    have hSum := add_le_add he1 (he2.trans (mul_le_mul_of_nonneg_left hg2 hE))
    calc
      _ ≤ E * logGauge m X + E * ((2 : ℝ) ^ m * logGauge m X) := hSum
      _ = (E * (1 + (2 : ℝ) ^ m)) * logGauge m X := by ring
      _ ≤ (E * (1 + (2 : ℝ) ^ m)) * ((1 + (2 : ℝ) ^ m) * l ^ m) :=
        mul_le_mul_of_nonneg_left hg1 (by positivity)
      _ = _ := by dsimp [T]; ring
  have hlCard : l ^ (m + 1) ≤ l ^ S.forms.card :=
    pow_le_pow_right₀ hl1 (by omega)
  have hσ : σ ≤ |σ| * l ^ m := by
    have hAbs := mul_le_mul_of_nonneg_left hlm (abs_nonneg σ)
    exact (le_abs_self σ).trans (by simpa only [mul_one] using hAbs)
  have hJump' : l ^ S.forms.card - σ ≤
      affinePrefixError S σ X + affinePrefixError S σ (X + 1) := hJump
  have hbound : l ^ (m + 1) ≤ A * l ^ m := by
    calc
      _ ≤ l ^ S.forms.card := hlCard
      _ ≤ σ + T * l ^ m := by linarith only [hJump', hErr]
      _ ≤ |σ| * l ^ m + T * l ^ m := add_le_add_right hσ _
      _ = _ := by dsimp [A]; ring
  rw [pow_succ, mul_comm (l ^ m) l] at hbound
  exact (not_le_of_gt hlA) ((mul_le_mul_right hlm0).mp hbound)

/-- Positivity of the target alone makes the low-rate hypothesis
self-contradictory, by native prime-power stripping and the jump bound. -/
theorem POSITIVE_AFFINE_TARGET_EXCLUDES_SUBORDER_LOG_RATE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ : ℝ) (hσ : 0 < σ) (m : ℕ) (hm : m < S.forms.card) :
    ¬ AffinePrefixLogRate S σ m := by
  intro h
  have hCorr := AFFINE_LOG_RATE_TO_NORMALIZED_CORRELATION S σ m h
  have hC : CofinalHits S.PrimePatternAt :=
    POSITIVE_CORRELATION_TO_COFINAL_PATTERN S hSlopes hσ hCorr
  exact COFINAL_PATTERNS_EXCLUDE_SUBORDER_LOG_RATE S hSlopes σ m hm hC h

/-- A signed spectral prefix cannot converge with a uniformly bounded
or merely linear-log unnormalized error in the twin case. -/
def WeilTwinLogRateAt (m : ℕ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    |(X : ℝ) * (spectralWeilGram X 0 2 - pairSingularConstant 2)| ≤
      E * logGauge m X

theorem WEIL_TWIN_EXCLUDES_SUBQUADRATIC_INTEGER_LOG_RATE
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (m : ℕ) (hm : m < 2) : ¬ WeilTwinLogRateAt m := by
  intro h
  let S := (pairPattern 2).toAffineSystem
  have hEligible : S.Eligible := pair_eligible_even 2 (by decide)
  have hσ : 0 < pairSingularConstant 2 :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2
  have hCard : S.forms.card = 2 := twin_forms_card
  have hlt : m < S.forms.card := by rwa [hCard]
  apply POSITIVE_AFFINE_TARGET_EXCLUDES_SUBORDER_LOG_RATE S hEligible.2.1
    (pairSingularConstant 2) hσ m hlt
  obtain ⟨E, hE, K, hK⟩ := h
  refine ⟨E, hE, max K 1, ?_⟩
  intro X hX
  have hX0 : 0 < X := by omega
  rw [← WEIL_UNNORMALIZED_ERROR_EQ_AFFINE_PREFIX_ERROR hW hRH 2 X
    (by decide) hX0]
  exact hK X (by omega)

end MasterPackage.AffinePrefixLogRateObstruction_uncompiled
