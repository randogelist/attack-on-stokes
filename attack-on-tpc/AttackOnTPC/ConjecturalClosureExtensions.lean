import AttackOnTPC.ConjecturalClosureProject
import AttackOnTPC.WeilShiftedCore
import AttackOnTPC.SignedMinorArcCore
import AttackOnTPC.QuarterFrontier

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open AttackOnTPC.WeilShifted
open AttackOnTPC.SignedMinorArc

namespace AttackOnTPC.ConjecturalClosure

/-!
Extend the consecutive closure chain to the actual finite Weil margins,
their ordered AHVRPNT limits, and qualitative weighted correlation.
All analytical background assumptions are explicit theorem arguments.

The signed minor-arc branch is quantitatively stronger: under its classical
circle and major-arc hypotheses it is equivalent to positive linear
correlation, which supplies the qualitative chain. No converse from TPC to
positive linear correlation or to the signed margin is asserted here.
-/

section WeilEquivalences

theorem EDGE_IFF_FINITE_WEIL_MARGIN (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) :
    EdgeSaturation A ↔ CofinalFiniteMargin A :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).symm.trans
    (TPC_IFF_COFINAL_FINITE_MARGIN A hA)

theorem CANONICAL_FINITE_MARGIN_IFF_WEIL_FINITE_MARGIN
    (hBand : WeilBandFormula) (hRH : PrincipalStripRH) :
    CofinalFiniteMargin canonicalReadout ↔ CofinalFiniteMargin weilReadout :=
  (TPC_IFF_COFINAL_FINITE_MARGIN canonicalReadout canonicalReadout_exact).symm.trans
    (TPC_IFF_COFINAL_FINITE_MARGIN weilReadout
      (WEIL_EXACT_RATIO_READOUT hBand hRH))

theorem WEIL_FINITE_MARGIN_IFF_ORDERED_MARGIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hSummable : ZeroKernelSummable) :
    CofinalFiniteMargin weilReadout ↔ CofinalOrderedMargin :=
  (ORDERED_MARGIN_IFF_FINITE_MARGIN hAHVR hSummable).symm

theorem CANONICAL_EDGE_IFF_ORDERED_WEIL_MARGIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hSummable : ZeroKernelSummable)
    (hBand : WeilBandFormula) (hRH : PrincipalStripRH) :
    EdgeSaturation canonicalReadout ↔ CofinalOrderedMargin :=
  (EDGE_IFF_FINITE_WEIL_MARGIN canonicalReadout canonicalReadout_exact).trans
    ((CANONICAL_FINITE_MARGIN_IFF_WEIL_FINITE_MARGIN hBand hRH).trans
      (WEIL_FINITE_MARGIN_IFF_ORDERED_MARGIN hAHVR hSummable))

theorem ORDERED_PROJECT_IFF_ORDERED_WEIL_MARGIN
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hReconstruction : ProjectReconstruction χ)
    (hSummable : ZeroKernelSummable) (hBand : WeilBandFormula)
    (hRH : PrincipalStripRH) :
    OrderedProjectClosure χ ↔ CofinalOrderedMargin :=
  (TPC_IFF_ORDERED_PROJECT χ (hAHVR 1 χ hχ)
    hReconstruction.1 hReconstruction.2).symm.trans
      (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE hAHVR hSummable hBand hRH)

end WeilEquivalences

section MovingQuarterGap

/-- Exact finite dual inversion is supplied by the existing logarithmic
test construction. Uniform moving-test accuracy remains an explicit input. -/
theorem TPC_IFF_LOGARITHMIC_QUARTER_GAP
    (χ : DirichletCharacter ℂ 1)
    (hAccuracy : QuarterGap.CofinalUniformQuarterAccuracy χ logarithmicDualTests) :
    TwinPrimeConjecture ↔ QuarterGap.CofinalQuarterGap χ logarithmicDualTests :=
  QuarterGap.TPC_IFF_COFINAL_QUARTER_GAP_OF_ACCURACY
    χ logarithmicDualTests (LOGARITHMIC_FINITE_DUAL_INVERSION χ) hAccuracy

theorem CANONICAL_FINITE_MARGIN_IFF_LOGARITHMIC_QUARTER_GAP
    (χ : DirichletCharacter ℂ 1)
    (hAccuracy : QuarterGap.CofinalUniformQuarterAccuracy χ logarithmicDualTests) :
    CofinalFiniteMargin canonicalReadout ↔
      QuarterGap.CofinalQuarterGap χ logarithmicDualTests :=
  (TPC_IFF_COFINAL_FINITE_MARGIN canonicalReadout canonicalReadout_exact).symm.trans
    (TPC_IFF_LOGARITHMIC_QUARTER_GAP χ hAccuracy)

theorem ORDERED_WEIL_MARGIN_IFF_LOGARITHMIC_QUARTER_GAP
    (χ : DirichletCharacter ℂ 1)
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hSummable : ZeroKernelSummable)
    (hBand : WeilBandFormula) (hRH : PrincipalStripRH)
    (hAccuracy : QuarterGap.CofinalUniformQuarterAccuracy χ logarithmicDualTests) :
    CofinalOrderedMargin ↔ QuarterGap.CofinalQuarterGap χ logarithmicDualTests :=
  (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE hAHVR hSummable hBand hRH).symm.trans
    (TPC_IFF_LOGARITHMIC_QUARTER_GAP χ hAccuracy)

end MovingQuarterGap

section QualitativeWeightedCorrelation

/-- Every fixed weighted prefix is eventually exceeded at some cutoff.
This contains no linear growth rate or density assumption. -/
def WeightedTailExhaustion (A : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ N : ℕ, prefixBound A R < weightedCorrelation A N

theorem TPC_IFF_WEIGHTED_TAIL_EXHAUSTION (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ WeightedTailExhaustion A := by
  classical
  constructor
  · intro hTPC R
    obtain ⟨n, hn, hTwin⟩ := hTPC R
    have hPair : pairWeight A n = 1 := by
      rw [pairWeight_eq_gram A hA n]
      simp [gramDiagonal, hTwin]
    have hPositive : 0 < weightedPair A n := by
      unfold weightedPair
      rw [hPair, one_mul]
      exact mul_pos
        (Real.log_pos (by exact_mod_cast hTwin.1.one_lt))
        (Real.log_pos (by exact_mod_cast hTwin.2.one_lt))
    have hPrefix : prefixBound A R ≤ prefixBound A n := by
      unfold prefixBound
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun j _ _ => weightedPair_nonneg A hA j)
    have hLast : weightedCorrelation A (n + 2) =
        prefixBound A n + weightedPair A n := by
      unfold weightedCorrelation prefixBound
      have hIndex : n + 2 - 1 = n + 1 := by omega
      rw [hIndex, Finset.sum_range_succ]
    refine ⟨n + 2, ?_⟩
    rw [hLast]
    linarith
  · intro hExhaustion R
    by_contra hnone
    have hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n :=
      fun n hn ht => hnone ⟨n, hn, ht⟩
    obtain ⟨N, hN⟩ := hExhaustion R
    exact (not_lt_of_ge
      (weightedCorrelation_bounded_of_empty_tail A hA R hEmpty N)) hN

theorem FINITE_WEIL_MARGIN_IFF_WEIGHTED_TAIL_EXHAUSTION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    CofinalFiniteMargin A ↔ WeightedTailExhaustion A :=
  (TPC_IFF_COFINAL_FINITE_MARGIN A hA).symm.trans
    (TPC_IFF_WEIGHTED_TAIL_EXHAUSTION A hA)

theorem ORDERED_WEIL_MARGIN_IFF_WEIGHTED_TAIL_EXHAUSTION
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hSummable : ZeroKernelSummable)
    (hBand : WeilBandFormula) (hRH : PrincipalStripRH) :
    CofinalOrderedMargin ↔ WeightedTailExhaustion weilReadout :=
  (ORDERED_MARGIN_IFF_FINITE_MARGIN hAHVR hSummable).trans
    (FINITE_WEIL_MARGIN_IFF_WEIGHTED_TAIL_EXHAUSTION weilReadout
      (WEIL_EXACT_RATIO_READOUT hBand hRH))

end QualitativeWeightedCorrelation

/-- Consecutive qualitative nodes; analytical transport remains explicit. -/
structure WeilClosureChain : Prop where
  edge_finite : EdgeSaturation canonicalReadout ↔
    CofinalFiniteMargin canonicalReadout
  finite_weil : CofinalFiniteMargin canonicalReadout ↔
    CofinalFiniteMargin weilReadout
  weil_ordered : CofinalFiniteMargin weilReadout ↔ CofinalOrderedMargin
  ordered_weighted : CofinalOrderedMargin ↔ WeightedTailExhaustion weilReadout

theorem WEIL_CLOSURE_CHAIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hSummable : ZeroKernelSummable)
    (hBand : WeilBandFormula) (hRH : PrincipalStripRH) : WeilClosureChain where
  edge_finite := EDGE_IFF_FINITE_WEIL_MARGIN canonicalReadout canonicalReadout_exact
  finite_weil := CANONICAL_FINITE_MARGIN_IFF_WEIL_FINITE_MARGIN hBand hRH
  weil_ordered := WEIL_FINITE_MARGIN_IFF_ORDERED_MARGIN hAHVR hSummable
  ordered_weighted :=
    ORDERED_WEIL_MARGIN_IFF_WEIGHTED_TAIL_EXHAUSTION hAHVR hSummable hBand hRH

section StrongSignedCorrelationBranch

/-- With the classical major term fixed, positive linear correlation
also forces a strictly positive signed minor-arc margin. -/
theorem SIGNED_MARGIN_OF_POSITIVE_LINEAR_CORRELATION
    (A : ℕ → ℝ) (hCircle : CircleCoefficientIdentity A)
    (hMajor : MajorArcAsymptotic A) (hGrowth : PositiveLinearCorrelation A) :
    SignedMinorArcMargin A := by
  obtain ⟨c, hc, hGrowth⟩ := hGrowth
  have hUpper : ∀ᶠ N : ℕ in atTop,
      majorContribution A N / (N : ℝ) < singularSeriesTwo + c / 2 :=
    (tendsto_order.1 hMajor).2 _ (by linarith)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hUpper
  refine ⟨c / 2, by positivity, ?_⟩
  intro R
  obtain ⟨N, hN, hPositive, hCorrelation⟩ := hGrowth (max R N0)
  have hMajorUpper := hN0 N ((le_max_right R N0).trans hN)
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hPositive
  have hRatio : c < weightedCorrelation A N / (N : ℝ) :=
    (lt_div_iff₀ hNReal).mpr hCorrelation
  rw [hCircle N, add_div] at hRatio
  refine ⟨N, (le_max_left R N0).trans hN, hPositive, ?_⟩
  linarith

theorem SIGNED_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION
    (A : ℕ → ℝ) (hCircle : CircleCoefficientIdentity A)
    (hMajor : MajorArcAsymptotic A) :
    SignedMinorArcMargin A ↔ PositiveLinearCorrelation A :=
  ⟨POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN A hCircle hMajor,
    SIGNED_MARGIN_OF_POSITIVE_LINEAR_CORRELATION A hCircle hMajor⟩

/-- The strong linear branch supplies the qualitative closure chain.
The reverse implication is not part of this theorem. -/
theorem POSITIVE_LINEAR_CORRELATION_TO_WEIGHTED_EXHAUSTION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hGrowth : PositiveLinearCorrelation A) : WeightedTailExhaustion A :=
  (TPC_IFF_WEIGHTED_TAIL_EXHAUSTION A hA).mp
    (TPC_OF_POSITIVE_LINEAR_CORRELATION A hA hGrowth)

theorem SIGNED_MARGIN_TO_WEIGHTED_EXHAUSTION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hCircle : CircleCoefficientIdentity A) (hMajor : MajorArcAsymptotic A)
    (hMinor : SignedMinorArcMargin A) : WeightedTailExhaustion A :=
  POSITIVE_LINEAR_CORRELATION_TO_WEIGHTED_EXHAUSTION A hA
    (POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN A hCircle hMajor hMinor)

end StrongSignedCorrelationBranch

end AttackOnTPC.ConjecturalClosure
