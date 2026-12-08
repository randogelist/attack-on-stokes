import MasterPackage.WeilLocalNumericalMargin_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilNumericalLogGapV42_uncompiled

open WeilLocalThreeHalvesHeight_uncompiled
open WeilLocalNumericalMargin_uncompiled
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open SelectedGaugeWindowEdges_uncompiled
open LogarithmicWindowReceiver_uncompiled
open WeilQuadraticHeightGapCriterion_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. A selected-window finite numerical maximum at height
O(Y^(3/2)) exactly receives the logarithmic least-gap law. The supplied
numerical readout family is a provider, not an asserted algorithm. -/

def LocalNumericalReadoutFamily (a : ℕ) (u : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ X Y : ℕ, 5 ≤ X → a ≤ X → X < Y → Y ≤ 2 * X →
    LocalNumericalAccuracy a X Y (u X Y)

def NumericalLogWindowMargin (u : ℕ → ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    (3 / 4 : ℝ) < numericalWindowMax
      (u X (selectedUpper (logGauge m) D X)) X
      (selectedUpper (logGauge m) D X)

theorem NUMERICAL_LOG_WINDOW_MARGIN_IFF_SELECTED_HITS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (u : ℕ → ℕ → ℕ → ℝ) (hNum : LocalNumericalReadoutFamily a u)
    (m : ℕ) :
    NumericalLogWindowMargin u m ↔ SelectedGaugeHits (pairPrimeAt 2) (logGauge m) := by
  constructor
  · rintro ⟨D, hD, K, hK⟩
    obtain ⟨J, hJ⟩ := selectedLogWidth_le_start m D hD
    refine ⟨D, hD, max K (max J (max 5 a)), ?_⟩
    intro X hX
    let Y := selectedUpper (logGauge m) D X
    have hKX : K ≤ X := by omega
    have hJX : J ≤ X := by omega
    have hX5 : 5 ≤ X := by omega
    have haX : a ≤ X := by omega
    have hXY : X < Y := by
      have hw := selectedWidth_pos (logGauge m) D X
      dsimp [Y, selectedUpper]
      omega
    have hY : Y ≤ 2 * X := by
      have hw := hJ X hJX
      dsimp [Y, selectedUpper]
      omega
    have he := (THREE_HALVES_NUMERICAL_WINDOW_EXACT hS hW hRH C hC hCount
      a X Y ha hScale haX hX5 hXY hY (u X Y)
      (hNum X Y hX5 haX hXY hY)).1
    obtain ⟨n, hn, hnY, hp⟩ := he.mp (hK X hKX)
    exact ⟨n, hn, hnY, hp.1, hp.2⟩
  · rintro ⟨D, hD, K, hK⟩
    obtain ⟨J, hJ⟩ := selectedLogWidth_le_start m D hD
    refine ⟨D, hD, max K (max J (max 5 a)), ?_⟩
    intro X hX
    let Y := selectedUpper (logGauge m) D X
    have hKX : K ≤ X := by omega
    have hJX : J ≤ X := by omega
    have hX5 : 5 ≤ X := by omega
    have haX : a ≤ X := by omega
    have hXY : X < Y := by
      have hw := selectedWidth_pos (logGauge m) D X
      dsimp [Y, selectedUpper]
      omega
    have hY : Y ≤ 2 * X := by
      have hw := hJ X hJX
      dsimp [Y, selectedUpper]
      omega
    obtain ⟨n, hn, hnY, hp⟩ := hK X hKX
    exact (THREE_HALVES_NUMERICAL_WINDOW_EXACT hS hW hRH C hC hCount
      a X Y ha hScale haX hX5 hXY hY (u X Y)
      (hNum X Y hX5 haX hXY hY)).1.mpr ⟨n, hn, hnY, hp.1, hp.2⟩

theorem THREE_HALVES_NUMERICAL_LOG_MARGIN_IFF_LEAST_GAP
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (u : ℕ → ℕ → ℕ → ℝ) (hNum : LocalNumericalReadoutFamily a u)
    (m : ℕ) :
    NumericalLogWindowMargin u m ↔ GaugeLeastGap (pairPrimeAt 2) (logGauge m) :=
  (NUMERICAL_LOG_WINDOW_MARGIN_IFF_SELECTED_HITS
    hS hW hRH C hC hCount a ha hScale u hNum m).trans
    (SELECTED_GAUGE_HITS_IFF_LEAST_GAP _ _ (logGauge_ge_one m))

theorem THREE_HALVES_NUMERICAL_CUBIC_MARGIN_IFF_TWIN_GAP
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (u : ℕ → ℕ → ℕ → ℝ) (hNum : LocalNumericalReadoutFamily a u) :
    NumericalLogWindowMargin u 3 ↔ GaugeLeastGap (pairPrimeAt 2) (logGauge 3) :=
  THREE_HALVES_NUMERICAL_LOG_MARGIN_IFF_LEAST_GAP
    hS hW hRH C hC hCount a ha hScale u hNum 3

end MasterPackage.WeilNumericalLogGapV42_uncompiled
