import MasterPackage.WeilUniformHeightWindows_uncompiled
import MasterPackage.WeilCertifiedSelectedWindows_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilQuadraticHeightGapCriterion_uncompiled

open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilWindowScalarCertificate_uncompiled
open WeilUniformHeightWindows_uncompiled
open SelectedGaugeWindowEdges_uncompiled
open LogarithmicWindowReceiver_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. A predetermined quadratic height replaces the existential
height in every sufficiently late selected logarithmic window. The
remaining conjectural input is a finite-max margin at that fixed height.
The explicit zero count, readout, and summability premises are retained. -/

def selectedUpper (g : ℕ → ℝ) (D : ℝ) (X : ℕ) : ℕ :=
  X + selectedWidth g D X

def QuadraticHeightSelectedMargin (C : ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    (3 / 4 : ℝ) < twinWindowMax (logarithmicTailBudget C)
      (quadraticWindowHeight (selectedUpper g D X)) X (selectedUpper g D X)

theorem QUADRATIC_HEIGHT_MARGIN_IFF_SELECTED_HITS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C) (g : ℕ → ℝ) :
    QuadraticHeightSelectedMargin C g ↔ SelectedGaugeHits (pairPrimeAt 2) g := by
  have hB := LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount
  constructor
  · rintro ⟨D, hD, K, hK⟩
    refine ⟨D, hD, max K 1, ?_⟩
    intro X hX
    let Y := selectedUpper g D X
    have hX1 : 1 ≤ X := (le_max_right K 1).trans hX
    have hM := hK X ((le_max_left K 1).trans hX)
    have hHalf : (1 / 2 : ℝ) < twinWindowMax (logarithmicTailBudget C)
        (quadraticWindowHeight Y) X Y :=
      (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans hM
    obtain ⟨n, hn, hnY, hp⟩ := WINDOW_MAX_SOUND hS hW hRH
      (logarithmicTailBudget C) hB (quadraticWindowHeight Y) X Y hX1 hHalf
    exact ⟨n, hn, hnY, hp.1, hp.2⟩
  · rintro ⟨D, hD, K, hK⟩
    obtain ⟨J, hJ⟩ := QUADRATIC_HEIGHT_EVENTUALLY_UNIFORM_ACCURACY hS C hC hCount
    refine ⟨D, hD, max K (max J 1), ?_⟩
    intro X hX
    let Y := selectedUpper g D X
    have hKX : K ≤ X := by omega
    have hJX : J ≤ X := by omega
    have hXY : X ≤ Y := by dsimp [Y, selectedUpper]; omega
    have hAcc := hJ Y (hJX.trans hXY)
    obtain ⟨n, hn, hnY, hp⟩ := hK X hKX
    have hMargin := WINDOW_MAX_COMPLETE_WITH_MARGIN hS hW hRH
      (logarithmicTailBudget C) hB (quadraticWindowHeight Y) X Y hAcc
      ⟨n, hn, hnY, hp.1, hp.2⟩
    exact (by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le hMargin

theorem QUADRATIC_HEIGHT_CUBIC_MARGIN_IFF_LEAST_GAP
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C) :
    QuadraticHeightSelectedMargin C (logGauge 3) ↔
      GaugeLeastGap (pairPrimeAt 2) (logGauge 3) :=
  (QUADRATIC_HEIGHT_MARGIN_IFF_SELECTED_HITS hS hW hRH C hC hCount _).trans
    (SELECTED_GAUGE_HITS_IFF_LEAST_GAP _ _ (logGauge_ge_one 3))

end MasterPackage.WeilQuadraticHeightGapCriterion_uncompiled
