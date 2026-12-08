import MasterPackage.WeilTwoPointGramV36_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilTwoPointMarginAtlasV36

open LiteralPairGramV35
open WeilTwoPointGramV36
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open AttackOnTPC.SignedMinorArc
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
# V36: three literal two-point margin formulations

This module identifies three positive normalized correlation criteria:

* cofinal positivity of the reconstructed Weil Gram;
* stable positivity at finite ordered reconstruction cutoffs;
* the old strict signed minor-arc margin, given the circle-coefficient
  identity and the specified major-arc asymptotic.

The full gap-two Hardy--Littlewood asymptotic implies these margins where
the relevant explicit formula and circle premises are supplied.

The equivalences do not establish that the margins hold. The ordered
finite-cutoff formulation requires eventual positivity at BOTH inner and
outer cutoffs, not just one favorable finite approximation. It is not a
computable rate or a terminating decision procedure for TPC.

Prepared uncompiled source.
-/

/-- Positive lower margin persisting at both ordered reconstruction cutoffs. -/
def CofinalStableFiniteWeilMargin : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ 0 < X ∧
      ∀ᶠ M : ℕ in atTop,
        ∀ᶠ L : ℕ in atTop, c < finiteWeilGram M L X 0 2

/-- Stable finite positivity and cofinal positive spectral Gram are equivalent
    using just the fixed-window inner/outer limit theorems. -/
theorem STABLE_FINITE_WEIL_MARGIN_IFF_SPECTRAL_MARGIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable) :
    CofinalStableFiniteWeilMargin ↔ WeilTwinPositiveMargin := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c/2, by positivity, ?_⟩
    intro R
    obtain ⟨X, hX, hXp, hM⟩ := h R
    have hm : ∀ᶠ M : ℕ in atTop, c ≤ middleWeilGram M X 0 2 :=
      hM.mono (fun M hL => ge_of_tendsto
        (AHVRPNT_WEIL_GRAM_INNER hAHVR M X 0 2)
        (hL.mono (fun _ hl => hl.le)))
    have hs : c ≤ spectralWeilGram X 0 2 :=
      ge_of_tendsto (AHVRPNT_WEIL_GRAM_OUTER hS X 0 2) hm
    exact ⟨X, hX, hXp, by linarith⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c/2, by positivity, ?_⟩
    intro R
    obtain ⟨X, hX, hXp, hg⟩ := h R
    refine ⟨X, hX, hXp, ?_⟩
    have hM : ∀ᶠ M : ℕ in atTop, c/2 < middleWeilGram M X 0 2 :=
      (tendsto_order.1 (AHVRPNT_WEIL_GRAM_OUTER hS X 0 2)).1 _
        (by linarith)
    exact hM.mono (fun M hm =>
      (tendsto_order.1 (AHVRPNT_WEIL_GRAM_INNER hAHVR M X 0 2)).1 _ hm)

/-- The literal stable finite spectral criterion supplies TPC. -/
theorem AHVRPNT_STABLE_FINITE_WEIL_MARGIN_TO_TPC
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : CofinalStableFiniteWeilMargin) : AttackOnTPC.TwinPrimeConjecture :=
  WEIL_TWIN_POSITIVE_MARGIN_TO_TPC hW hRH
    ((STABLE_FINITE_WEIL_MARGIN_IFF_SPECTRAL_MARGIN hAHVR hS).mp h)

/-- Universal RH may supply the principal strip RH hypothesis only with
    explicit actual principal-zeta coverage. -/
theorem UNIVERSAL_RH_AHVRPNT_STABLE_FINITE_WEIL_MARGIN_TO_TPC
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (hURH : UNIVERSAL_RH_PLUS U) (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (h : CofinalStableFiniteWeilMargin) : AttackOnTPC.TwinPrimeConjecture :=
  AHVRPNT_STABLE_FINITE_WEIL_MARGIN_TO_TPC hAHVR hS hW
    (universal_to_principal U C hURH) h

/-- Both normalized pair masses have the same strict positive-limsup criterion. -/
theorem PRIME_LOG_MARGIN_IFF_WEIGHTED_MARGIN :
    CofinalPositive (fun X : ℕ => pairPrimeLogMass 2 X / (X : ℝ)) ↔
      CofinalPositive (fun X : ℕ => pairWeightedMass 2 X / (X : ℝ)) := by
  have he := PAIR_LOG_MASS_NORMALIZED_ERROR_VANISHES 2 (by decide) (by decide)
  constructor
  · intro h
    apply cofinalPositive_of_vanishing_difference h
    simpa only [neg_sub, neg_zero] using he.neg
  · intro h
    exact cofinalPositive_of_vanishing_difference h he

theorem WEIL_TWIN_MARGIN_IFF_PRIME_LOG_MARGIN
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) :
    WeilTwinPositiveMargin ↔
      CofinalPositive (fun X : ℕ => pairPrimeLogMass 2 X / (X : ℝ)) := by
  have he : (fun X : ℕ => spectralWeilGram X 0 2) =
      fun X : ℕ => pairWeightedMass 2 X / (X : ℝ) := by
    funext X
    rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X 0 2, pairGramEntry_zero_eq]
  unfold WeilTwinPositiveMargin
  rw [he]
  exact PRIME_LOG_MARGIN_IFF_WEIGHTED_MARGIN.symm

/-- Exact cutoff translation preserves positive linear growth, up to a
    harmless constant factor. -/
theorem PRIME_LOG_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    CofinalPositive (fun X : ℕ => pairPrimeLogMass 2 X / (X : ℝ)) ↔
      PositiveLinearCorrelation A := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c/2, by positivity, ?_⟩
    intro R
    obtain ⟨X, hX, hXp, hmass⟩ := h (max R 2)
    have hR : R ≤ X := (le_max_left R 2).trans hX
    have hx2 : 2 ≤ X := (le_max_right R 2).trans hX
    have hx : 0 < (X : ℝ) := by exact_mod_cast hXp
    have hx2r : (2 : ℝ) ≤ X := by exact_mod_cast hx2
    have hmass' := (lt_div_iff₀ hx).mp hmass
    refine ⟨X+2, by omega, by omega, ?_⟩
    rw [SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS A hA X]
    push_cast
    have hle : c/2*((X : ℝ)+2) ≤ c*(X : ℝ) := by
      nlinarith [mul_nonneg hc.le (show 0 ≤ (X : ℝ)-2 by linarith)]
    exact hle.trans_lt hmass'
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro R
    obtain ⟨N, hN, _hNp, hmass⟩ := h (max (R+2) 3)
    let X := N-2
    have hRN : R+2 ≤ N := (le_max_left _ _).trans hN
    have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
    have hXR : R ≤ X := by dsimp [X]; omega
    have hXp : 0 < X := by dsimp [X]; omega
    have hXeq : X+2 = N := by dsimp [X]; omega
    have hXN : (X : ℝ) ≤ N := by
      exact_mod_cast (show X ≤ N by dsimp [X]; omega)
    have hx : 0 < (X : ℝ) := by exact_mod_cast hXp
    have hCorr : weightedCorrelation A N = pairPrimeLogMass 2 X := by
      rw [← hXeq, SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS A hA X]
    refine ⟨X, hXR, hXp, (lt_div_iff₀ hx).2 ?_⟩
    rw [hCorr] at hmass
    exact (mul_le_mul_of_nonneg_left hXN hc.le).trans_lt hmass

/-- The previously available signed-minor-arc implication also has a
    reverse direction at the positive linear correlation scale. -/
theorem POSITIVE_LINEAR_CORRELATION_IFF_SIGNED_MINOR_ARC_MARGIN
    (A : ℕ → ℝ) (hCircle : CircleCoefficientIdentity A)
    (hMajor : MajorArcAsymptotic A) :
    PositiveLinearCorrelation A ↔ SignedMinorArcMargin A := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.1 hMajor).2 (singularSeriesTwo+c/2) (by linarith))
    refine ⟨c/2, by positivity, ?_⟩
    intro R
    obtain ⟨N, hN, hNp, hCorr⟩ := h (max K R)
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hNp
    have hUpper := hK N ((le_max_left K R).trans hN)
    have hLower := (lt_div_iff₀ hNr).2 hCorr
    rw [hCircle N, add_div] at hLower
    exact ⟨N, (le_max_right K R).trans hN, hNp, by linarith⟩
  · exact POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN A hCircle hMajor

/-- Cross-package bridge: one actual spectral margin, or the existing
    signed minor-arc margin, are the same remaining growth condition under
    the exact readout and classical circle/major-arc hypotheses. -/
theorem WEIL_TWIN_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hCircle : CircleCoefficientIdentity A) (hMajor : MajorArcAsymptotic A) :
    WeilTwinPositiveMargin ↔ SignedMinorArcMargin A :=
  (WEIL_TWIN_MARGIN_IFF_PRIME_LOG_MARGIN hW hRH).trans
    ((PRIME_LOG_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION A hA).trans
      (POSITIVE_LINEAR_CORRELATION_IFF_SIGNED_MINOR_ARC_MARGIN A hCircle hMajor))

/-- The complete stable finite / spectral / signed-minor-arc atlas. -/
theorem STABLE_FINITE_WEIL_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hCircle : CircleCoefficientIdentity A) (hMajor : MajorArcAsymptotic A) :
    CofinalStableFiniteWeilMargin ↔ SignedMinorArcMargin A :=
  (STABLE_FINITE_WEIL_MARGIN_IFF_SPECTRAL_MARGIN hAHVR hS).trans
    (WEIL_TWIN_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN A hA hW hRH hCircle hMajor)

/-- The full spectral pair asymptotic is sufficient for the old signed
    minor-arc margin; no converse asymptotic is claimed. -/
theorem WEIL_TWIN_ASYMPTOTIC_TO_SIGNED_MINOR_ARC_MARGIN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hCircle : CircleCoefficientIdentity A) (hMajor : MajorArcAsymptotic A)
    (h : WeilPairLaw 2) : SignedMinorArcMargin A :=
  (WEIL_TWIN_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN A hA hW hRH hCircle hMajor).mp
    (WEIL_TWIN_ASYMPTOTIC_TO_POSITIVE_MARGIN h)

end MasterPackage.WeilTwoPointMarginAtlasV36

#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.STABLE_FINITE_WEIL_MARGIN_IFF_SPECTRAL_MARGIN
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.AHVRPNT_STABLE_FINITE_WEIL_MARGIN_TO_TPC
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.UNIVERSAL_RH_AHVRPNT_STABLE_FINITE_WEIL_MARGIN_TO_TPC
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.PRIME_LOG_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.POSITIVE_LINEAR_CORRELATION_IFF_SIGNED_MINOR_ARC_MARGIN
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.WEIL_TWIN_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN
#print axioms MasterPackage.WeilTwoPointMarginAtlasV36.STABLE_FINITE_WEIL_MARGIN_IFF_SIGNED_MINOR_ARC_MARGIN
