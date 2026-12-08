import MasterPackage.IndependentLogGapSharp_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentLogGapMaster

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentLiteralTestMaster IndependentCountableSharpTests
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open IndependentNormalizedMasterClosure IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentLogGapWindows IndependentLogGapSharp
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open IndependentCofinalGramEdges IndependentRelativeMeshTauberian
open IndependentSubsqrtGramDensity IndependentSubsqrtSharpFrontdoor
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30 AffineSingularSeriesConvergenceV34
open FinitePoissonMasterWindowEdges ArithmeticSpecialisations
open NativeCayleyMinimalAX GoldbachSectorGPRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The local bracket condition gives a full-sequence master equivalence.
The comparison of sufficient cumulative rates is about nonnegative
sequences: no rate is proved for the literal master energy.
-/

theorem SUBSQRT_ZERO_IMPLIES_LOG_GAP_ZERO (f : ℕ → ℝ)
    (hf : ∀ n, 0≤f n) (h : SubsqrtZero f) : LogGapZero f := by
  obtain ⟨L,hL⟩ := eventually_log_ge_one
  change Tendsto (scaledPrefix f) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) (ε/2) (by linarith)
  refine ⟨max R (max 1 L),?_⟩
  intro X hX
  have hX1 : 1≤X := (le_max_left 1 L).trans ((le_max_right _ _).trans hX)
  have hl := hL X ((le_max_right 1 L).trans ((le_max_right _ _).trans hX))
  have hg := gapScale_pos X hX1 hl
  have hroot := IndependentMovingWidthScalars.logRoot_ge_one hl
  have hS : Real.sqrt ((X+1:ℕ):ℝ)≤2*gapScale X := by
    have hc : ((X+1:ℕ):ℝ)≤4*(X:ℝ) := by
      push_cast
      have hh : (1:ℝ)≤X := by exact_mod_cast hX1
      linarith
    have hh := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at hh
    have hmul := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (X:ℝ))
    unfold gapScale
    nlinarith only [hh,hmul]
  have hsum : 0≤∑ n ∈ Finset.range (X+1), f n :=
    Finset.sum_nonneg (fun n _ => hf n)
  have hsmall := hR X ((le_max_left _ _).trans hX)
  rw [Real.dist_eq,sub_zero] at hsmall
  have hsub : subsqrtMean f X<ε/2 := (le_abs_self _).trans_lt hsmall
  have hbound : scaledPrefix f X≤2*subsqrtMean f X := by
    unfold scaledPrefix subsqrtMean
    have hd : 0<Real.sqrt ((X+1:ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have h' := mul_le_mul_of_nonneg_left hS hsum
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hg hd).mpr
    nlinarith only [h']
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hsum hg.le)]
  linarith only [hbound,hsub]

theorem LOG_GAP_ZERO_IMPLIES_CESARO_ZERO (f : ℕ → ℝ)
    (hf : ∀ n,0≤f n) (h : LogGapZero f) : CesaroZero f := by
  obtain ⟨L,hL⟩ := eventually_log_ge_one
  change Tendsto (prefixMean f) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨max R (max 1 L),?_⟩
  intro X hX
  have hX1 : 1≤X := (le_max_left 1 L).trans ((le_max_right _ _).trans hX)
  have hl := hL X ((le_max_right 1 L).trans ((le_max_right _ _).trans hX))
  have hg := gapScale_pos X hX1 hl
  have hsum : 0≤∑ n ∈ Finset.range (X+1), f n :=
    Finset.sum_nonneg (fun n _ => hf n)
  have hbound : prefixMean f X≤scaledPrefix f X :=
    div_le_div_of_nonneg_left hsum hg
      ((gapScale_le_self X).trans (by linarith))
  have hsmall := hR X ((le_max_left _ _).trans hX)
  rw [Real.dist_eq,sub_zero] at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prefixMean_nonneg f hf X)]
  exact hbound.trans_lt ((le_abs_self _).trans_lt hsmall)

theorem RELATIVE_GRAM_BRACKETS_TO_FULL_AFFINE
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (hb : RelativeGoodBrackets (packedGramEnergy (globalRepairedTower U AX P) cut)) :
    AffineNormalizedCorrelationSector := by
  let M := globalRepairedTower U AX P
  intro S hS
  have hp := GRAM_GOOD_BRACKETS_TO_COORDINATE_BRACKETS M cut hc hb (packedAffineIndex S)
  have hp' : TargetGoodBrackets (fun X => S.weightedCorrelation X / (X:ℝ))
      S.singularSeries := by
    simpa only [M,packedAffineValue U AX P S hS,packedAffineTarget U AX P S hS] using hp
  exact MONOTONE_PREFIX_LIMIT_OF_GOOD_BRACKETS S.weightedCorrelation
    (weightedCorrelation_monotone S) S.singularSeries
    (AffineSingularSeriesPositivityV33.ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
      S hS.2.2 (hs S hS)).le hp'

/-- The selected-test family is fixed beforehand. Only after the
local modulus recovers its convergence do we construct the provider. -/
theorem NATIVE_LITERAL_LOG_GAP_BRACKETS_TO_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGoodBrackets
      (packedGramEnergy (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut)) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  have ht := LOG_GAP_BRACKETS_TO_SELECTED_TESTS U AX cut hc h
  let P := presentationOfLiteralTestConvergence ht
  have he : literalTestTower U AX=globalRepairedTower U AX P :=
    literalTestTower_eq_repaired U AX ht
  have hb := LOG_GAP_BRACKETS_TO_RELATIVE _ h
  change RelativeGoodBrackets (packedGramEnergy (literalTestTower U AX) cut) at hb
  rw [he] at hb
  have hs := NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
  have hlate := RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL _ hb
  have hRG := COFINAL_GRAM_SMALLNESS_TO_RH_AND_GOLDBACH U AX P cut hc hlate
  have ha := RELATIVE_GRAM_BRACKETS_TO_FULL_AFFINE U AX P cut hc hs hb
  have htail := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL ha
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
  have hOne := SHARP_LIFT_IFF_LITERAL_AHVRPNT.mpr
    (LITERAL_TEST_CONVERGENCE_IFF_SHARP.mp ht)
  intro sector
  cases sector with
  | zeroLine => exact (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      AX.AX_CAYLEY_STRUCTURAL U).mp hRG.1
  | onePoint => exact hOne
  | affineCorrelation => exact AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr ⟨hs,ha⟩
  | affineTail => exact htail
  | twinPair => exact AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp (AFFINE_TAIL_TO_TWIN_PRIME htail)
  | goldbachReflection =>
    obtain ⟨φ,hφ,hp⟩ := (COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE _ cut hc).mp hlate
    have hg := hp 3
    simp only [packed_goldbach_moment U AX P,packed_goldbach_target U AX P] at hg
    exact CofinalLiteralEdges.GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE φ hφ hg

theorem NATIVE_LITERAL_LOG_GAP_BRACKETS_IFF_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    LogGapGoodBrackets
      (packedGramEnergy (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) ↔
      MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS :=
  ⟨NATIVE_LITERAL_LOG_GAP_BRACKETS_TO_MASTER U cut hc,
    fun h => FULL_ZERO_TO_LOG_GAP_BRACKETS _
      ((NATIVE_LITERAL_TOWER_GRAM_ZERO_IFF_MASTER U cut hc).mpr h)⟩

def LogGapGramRoot (M : HausdorffMomentData) (cut : ℕ → ℕ) : Prop :=
  LogGapZero (packedGramEnergy M cut)

theorem NATIVE_LITERAL_LOG_GAP_GRAM_TO_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS := by
  let M := literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  exact NATIVE_LITERAL_LOG_GAP_BRACKETS_TO_MASTER U cut hc
    (LOG_GAP_ZERO_TO_BRACKETS (packedGramEnergy M cut)
      (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h)

theorem NATIVE_LITERAL_LOG_GAP_GRAM_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    (NATIVE_LITERAL_LOG_GAP_GRAM_TO_MASTER U cut hc h)

theorem NATIVE_LITERAL_LOG_GAP_GRAM_TO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS)) ∧
      CHALLENGERS U := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  let M := literalTestTower U AX
  have hb := LOG_GAP_ZERO_TO_BRACKETS (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  have ht := LOG_GAP_BRACKETS_TO_SELECTED_TESTS U AX cut hc hb
  let P := presentationOfLiteralTestConvergence ht
  have he : literalTestTower U AX=globalRepairedTower U AX P :=
    literalTestTower_eq_repaired U AX ht
  rw [he]
  apply NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS U P
  exact (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).mp
    (NATIVE_LITERAL_LOG_GAP_BRACKETS_TO_MASTER U cut hc hb)

#print axioms SUBSQRT_ZERO_IMPLIES_LOG_GAP_ZERO
#print axioms LOG_GAP_ZERO_IMPLIES_CESARO_ZERO
#print axioms NATIVE_LITERAL_LOG_GAP_BRACKETS_IFF_MASTER
#print axioms NATIVE_LITERAL_LOG_GAP_GRAM_TO_MASTER_AND_CHALLENGERS

end MasterPackage.IndependentLogGapMaster
