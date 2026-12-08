import MasterPackage.RelativePrimePatternGaps_uncompiled
import MasterPackage.WeilTwoPointGramV36_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.WeilRelativeGapEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceV34
open LiteralPairGramV35
open AHVRTwoPointPairBridgeV35
open WeilTwoPointGramV36
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open RelativePrimePatternGaps_uncompiled
open AffineProportionalWindows_uncompiled

/-! UNCOMPILED. Stronger receiving edge from full Weil pair asymptotics
to vanishing relative gaps. A mere cofinal positive margin is NOT
enough for this result. The Weil band formula and RH remain explicit. -/

theorem ALL_AFFINE_GP_TO_RELATIVE_WINDOW_HITS
    (h : GPTraceMomentRib.GPTraceMomentAt affineCorrelationTraceData
      .affineCorrelation) :
    ∀ S : FiniteAffineSystem, S.Eligible → RelativeWindowHits S.PrimePatternAt := by
  intro S hS
  exact AFFINE_CORRELATION_TO_RELATIVE_WINDOW_HITS S hS.2.1
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
    (AFFINE_CORRELATION_TRACE_TO_SECTOR h S hS)

theorem LITERAL_PAIR_LAW_TO_RELATIVE_WINDOW_HITS
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (h : LiteralPairLaw d) :
    RelativeWindowHits (pairPrimeAt d) := by
  let S := (pairPattern d).toAffineSystem
  have hS : S.Eligible := pair_eligible_even d he
  have hc : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 S.singularSeries) := by
    change Tendsto (fun X : ℕ => (pairPattern d).weightedCorrelation X / (X : ℝ))
      atTop (𝓝 (pairSingularConstant d))
    simpa only [pair_weightedCorrelation_eq d _ hd] using h
  have hW := AFFINE_CORRELATION_TO_RELATIVE_WINDOW_HITS S hS.2.1
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2 hc
  intro ε hε
  obtain ⟨K, hK⟩ := hW ε hε
  refine ⟨K, ?_⟩
  intro X hX
  obtain ⟨n, hn, hnr, hp⟩ := hK X hX
  exact ⟨n, hn, hnr, (pair_primePattern_iff d n).mp hp⟩

theorem WEIL_PAIR_LAW_TO_RELATIVE_WINDOW_HITS
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (h : WeilPairLaw d) :
    RelativeWindowHits (pairPrimeAt d) :=
  LITERAL_PAIR_LAW_TO_RELATIVE_WINDOW_HITS d hd he
    ((WEIL_PAIR_LAW_IFF_LITERAL_PAIR_LAW hW hRH d).mp h)

theorem WEIL_TWIN_LAW_TO_NEXT_HIT_RATIO_ONE
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilPairLaw 2) (hC : CofinalHits (pairPrimeAt 2)) :
    Tendsto (nextHitRatio (pairPrimeAt 2) hC) atTop (𝓝 1) :=
  (RELATIVE_WINDOW_HITS_IFF_NEXT_HIT_RATIO_ONE (pairPrimeAt 2) hC).mp
    (WEIL_PAIR_LAW_TO_RELATIVE_WINDOW_HITS hW hRH 2 (by decide) (by decide) h)

theorem WEIL_TWIN_LAW_TO_SUBLINEAR_NEXT_GAP
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilPairLaw 2) :
    ∃ hC : CofinalHits (pairPrimeAt 2),
      Tendsto (fun X : ℕ =>
        ((nextHit (pairPrimeAt 2) hC X : ℝ) - (X : ℝ)) / (X : ℝ))
        atTop (𝓝 0) := by
  let hC : CofinalHits (pairPrimeAt 2) :=
    relativeWindows_to_cofinal
      (WEIL_PAIR_LAW_TO_RELATIVE_WINDOW_HITS hW hRH 2 (by decide) (by decide) h)
  exact ⟨hC, (NEXT_HIT_RATIO_ONE_IFF_SUBLINEAR_GAP (pairPrimeAt 2) hC).mp
    (WEIL_TWIN_LAW_TO_NEXT_HIT_RATIO_ONE hW hRH h hC)⟩

end MasterPackage.WeilRelativeGapEdges_uncompiled
