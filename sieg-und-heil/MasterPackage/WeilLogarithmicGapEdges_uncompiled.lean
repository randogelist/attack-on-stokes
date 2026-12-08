import MasterPackage.AffineLocalLogMargin_uncompiled
import MasterPackage.WeilQuantitativeWindowEdges_uncompiled
import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilLogarithmicGapEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffinePrimePowerStrippingV31
open AffineFiniteWindowError_uncompiled
open AffineLocalPowerAbsorption_uncompiled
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

/-! UNCOMPILED. A signed local Weil increment replaces global convergence
of all prefix Gram entries. For twins, a positive local margin above a
cubic logarithmic threshold implies a cubic-logarithmic least gap.
All Weil readout premises and the local margin itself remain explicit. -/

def spectralPairPrefix (d X : ℕ) : ℝ :=
  (X : ℝ) * spectralWeilGram X 0 d

def spectralPairIncrement (d X Y : ℕ) : ℝ :=
  spectralPairPrefix d Y - spectralPairPrefix d X

theorem spectralPairPrefix_eq_weightedCorrelation
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d X : ℕ) (hd : 0 < d) (hX : 0 < X) :
    spectralPairPrefix d X = (pairPattern d).toAffineSystem.weightedCorrelation X := by
  have hx : (X : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hX)
  unfold spectralPairPrefix
  rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH, pairGramEntry_zero_eq]
  change (X : ℝ) * (pairWeightedMass d X / (X : ℝ)) =
    (pairPattern d).weightedCorrelation X
  rw [pair_weightedCorrelation_eq d X hd]
  field_simp [hx] <;> ring

theorem WEIL_INCREMENT_EQ_LITERAL_WEIGHTED_WINDOW
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d X Y : ℕ) (hd : 0 < d) (hX : 0 < X) (hXY : X ≤ Y) :
    spectralPairIncrement d X Y =
      affineTailWeightedMass (pairPattern d).toAffineSystem (X + 1) Y := by
  unfold spectralPairIncrement
  rw [spectralPairPrefix_eq_weightedCorrelation hW hRH d X hd hX,
    spectralPairPrefix_eq_weightedCorrelation hW hRH d Y hd (hX.trans_le hXY)]
  have hs := weightedCorrelation_window_split (pairPattern d).toAffineSystem X Y hXY
  linarith only [hs]

def WeilPairLocalLogMargin (d : ℕ) : Prop :=
  WindowMargin (spectralPairIncrement d)
    (logGauge (localLogExponent (pairPattern d).toAffineSystem))

theorem WEIL_LOCAL_MARGIN_IFF_LITERAL_WEIGHTED
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) :
    WeilPairLocalLogMargin d ↔ AffineWeightedLogMargin (pairPattern d).toAffineSystem := by
  constructor
  · rintro ⟨c, hc, D, hD, K, hK⟩
    refine ⟨c, hc, D, hD, max K 1, ?_⟩
    intro X Y hX hXY hY hw
    have hX0 : 0 < X := by omega
    rw [← WEIL_INCREMENT_EQ_LITERAL_WEIGHTED_WINDOW hW hRH d X Y hd hX0 hXY.le]
    exact hK X Y (by omega) hXY hY hw
  · rintro ⟨c, hc, D, hD, K, hK⟩
    refine ⟨c, hc, D, hD, max K 1, ?_⟩
    intro X Y hX hXY hY hw
    have hX0 : 0 < X := by omega
    rw [WEIL_INCREMENT_EQ_LITERAL_WEIGHTED_WINDOW hW hRH d X Y hd hX0 hXY.le]
    exact hK X Y (by omega) hXY hY hw

theorem WEIL_LOCAL_MARGIN_IFF_LITERAL_PRIME
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) :
    WeilPairLocalLogMargin d ↔ AffinePrimeLogMargin (pairPattern d).toAffineSystem :=
  (WEIL_LOCAL_MARGIN_IFF_LITERAL_WEIGHTED hW hRH d hd).trans
    (AFFINE_WEIGHTED_LOG_MARGIN_IFF_PRIME_MARGIN _ (pair_eligible_even d he).2.1)

theorem WEIL_LOCAL_LOG_MARGIN_TO_PAIR_WINDOWS
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (h : WeilPairLocalLogMargin d) :
    GaugeWindowHits (pairPrimeAt d)
      (logGauge (localLogExponent (pairPattern d).toAffineSystem)) := by
  obtain ⟨D, hD, K, hK⟩ := AFFINE_PRIME_LOG_MARGIN_TO_WINDOWS _
    ((WEIL_LOCAL_MARGIN_IFF_LITERAL_PRIME hW hRH d hd he).mp h)
  refine ⟨D, hD, K, ?_⟩
  intro X Y hX hXY hY hw
  obtain ⟨n, hn, hnY, hp⟩ := hK X Y hX hXY hY hw
  exact ⟨n, hn, hnY, (pair_primePattern_iff d n).mp hp⟩

theorem WEIL_TWIN_LOCAL_MARGIN_TO_CUBIC_LOG_GAP
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilPairLocalLogMargin 2) :
    GaugeLeastGap (pairPrimeAt 2) (logGauge 3) := by
  have hWin := WEIL_LOCAL_LOG_MARGIN_TO_PAIR_WINDOWS hW hRH 2
    (by decide) (by decide) h
  have hExp : localLogExponent (pairPattern 2).toAffineSystem = 3 := by
    unfold localLogExponent
    rw [twin_forms_card] <;> decide
  rw [hExp] at hWin
  exact LOG_WINDOWS_TO_LEAST_GAP (pairPrimeAt 2) 3 hWin

/-- The prefix-rate specialization is optional; the local increment
criterion above is the weaker direct receiver. -/
def WeilPairPrefixLogRate (d : ℕ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    |(X : ℝ) * (spectralWeilGram X 0 d - pairSingularConstant d)| ≤
      E * logGauge (localLogExponent (pairPattern d).toAffineSystem) X

theorem WEIL_PREFIX_LOG_RATE_TO_LOCAL_MARGIN
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d)
    (h : WeilPairPrefixLogRate d) : WeilPairLocalLogMargin d := by
  let S := (pairPattern d).toAffineSystem
  have hs : S.Eligible := pair_eligible_even d he
  have hσ : 0 < pairSingularConstant d :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hs).2
  have hRate : AffinePrefixLogRate S (pairSingularConstant d)
      (localLogExponent S) := by
    obtain ⟨E, hE, K, hK⟩ := h
    refine ⟨E, hE, max K 1, ?_⟩
    intro X hX
    have hX0 : 0 < X := by omega
    rw [← WEIL_UNNORMALIZED_ERROR_EQ_AFFINE_PREFIX_ERROR hW hRH d X hd hX0]
    exact hK X (by omega)
  exact (WEIL_LOCAL_MARGIN_IFF_LITERAL_WEIGHTED hW hRH d hd).mpr
    (AFFINE_PREFIX_LOG_RATE_TO_LOCAL_MARGIN S (pairSingularConstant d) hσ hRate)

theorem WEIL_TWIN_PREFIX_LOG_RATE_TO_CUBIC_GAP
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilPairPrefixLogRate 2) :
    GaugeLeastGap (pairPrimeAt 2) (logGauge 3) :=
  WEIL_TWIN_LOCAL_MARGIN_TO_CUBIC_LOG_GAP hW hRH
    (WEIL_PREFIX_LOG_RATE_TO_LOCAL_MARGIN hW hRH 2 (by decide) (by decide) h)

end MasterPackage.WeilLogarithmicGapEdges_uncompiled
