import MasterPackage.IndependentCesaroWindowEdges_uncompiled
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentCesaroMasterEdges

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentRawCoordinateStability
open IndependentCofinalGramEdges IndependentRelativeMeshTauberian
open IndependentOnePointTauberian IndependentCesaroWindowEdges
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30 AffineSingularSeriesConvergenceV34
open FinitePoissonMasterWindowEdges NativeCayleyMinimalAX GoldbachSectorGPRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Averaged nonnegative Gram loss gives relative good brackets directly.
The affine monotone prefix argument needs no signed-statistic regularity.
The one-point sector additionally needs relative slow oscillation, or
another genuine cutoff-variation estimate. No such arithmetic estimate
is asserted unconditionally here.
-/

theorem FULL_ZERO_TO_CESARO_ZERO (f : ℕ → ℝ)
    (h : Tendsto f atTop (𝓝 0)) : CesaroZero f := by
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop K] with n hn
    omega
  have ht := h.cesaro.comp hs
  simpa only [CesaroZero, prefixMean, Function.comp_def, Nat.cast_add,
    Nat.cast_one, div_eq_mul_inv, mul_comm] using ht

/-- A small Gram energy bounds a specified original coordinate, provided
the cofinal budget has admitted it. The threshold is strictly positive
and depends on that coordinate's encoded target, not on the cutoff. -/
theorem EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE
    (M : HausdorffMomentData) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      packedGramEnergy M cut r < c →
      |packedMoment M r n - packedTarget M n| < ε := by
  let μ : ℝ := targetMargin (packedTarget M n)
  let w : ℝ := dyadicWeight n
  let η : ℝ := min (μ/2) (ε*((μ/2)*μ)/2)
  have hμ : 0 < μ := targetMargin_pos _
  have hw : 0 < w := dyadicWeight_pos _
  have hd : 0 < (μ/2)*μ := mul_pos (half_pos hμ) hμ
  have hη : 0 < η := lt_min (half_pos hμ) (by positivity)
  have hη1 : η ≤ μ/2 := min_le_left _ _
  have hη2 : η ≤ ε*((μ/2)*μ)/2 := min_le_right _ _
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_atTop.1 hc) (n+1))
  refine ⟨(w*η)^2/2, by positivity, R, ?_⟩
  intro r hr he
  have hcut : n < cut r := by have := hR r hr; omega
  have hsq := packed_mass_sq_le_energy M cut r n hcut
  let e : ℝ := encodedMass n (packedMoment M r n) -
    encodedMass n (packedTarget M n)
  change e^2 ≤ 2*packedGramEnergy M cut r at hsq
  have hab : |e| ≤ w*η := by
    by_contra! hbad
    have hpos : 0 < w*η := mul_pos hw hη
    have habs : 0 < |e| := hpos.trans hbad
    have hh := mul_lt_mul hbad hbad.le hpos.le habs
    nlinarith only [hh, sq_abs e, hsq, he]
  have hratio : w*η / dyadicWeight n = η := by
    change w*η/w = η
    field_simp [hw.ne']
  have hsmall : w*η/dyadicWeight n ≤ targetMargin (packedTarget M n)/2 := by
    rw [hratio]
    exact hη1
  have hraw := RAW_DIFFERENCE_OF_ENCODED_MASS_ERROR n
    (packedMoment M r n) (packedTarget M n) (w*η) hab hsmall
  rw [hratio] at hraw
  change |packedMoment M r n - packedTarget M n| ≤ η/((μ/2)*μ) at hraw
  have hlast : η/((μ/2)*μ) ≤ ε/2 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hη2]
  exact (hraw.trans hlast).trans_lt (by linarith)

def TargetGoodBrackets (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
    ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
      ∃ A B : ℕ, K ≤ A ∧ 0 < A ∧ A ≤ X ∧ X ≤ B ∧
        (1-δ)*(X : ℝ) ≤ (A : ℝ) ∧ (B : ℝ) ≤ (1+δ)*(X : ℝ) ∧
        |f A-b| < ε ∧ |f B-b| < ε

theorem GRAM_GOOD_BRACKETS_TO_COORDINATE_BRACKETS
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : RelativeGoodBrackets (packedGramEnergy M cut)) (n : ℕ) :
    TargetGoodBrackets (fun r => packedMoment M r n) (packedTarget M n) := by
  intro ε hε δ hδ K
  obtain ⟨c, hc0, J, hJ⟩ := EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE M cut hc n ε hε
  obtain ⟨R, hR⟩ := h c hc0 δ hδ (max K J)
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨A, B, hA, ha, hax, hxb, hca, hcb, hea, heb⟩ := hR X hX
  have hAJ := (le_max_right K J).trans hA
  have hAK := (le_max_left K J).trans hA
  exact ⟨A,B,hAK,ha,hax,hxb,hca,hcb,hJ A hAJ hea,
    hJ B (hAJ.trans (hax.trans hxb)) heb⟩

/-- Monotonicity transfers a target approached on both sides of every
large X. No fixed common selected sequence is necessary. -/
theorem MONOTONE_PREFIX_LIMIT_OF_GOOD_BRACKETS
    (F : ℕ → ℝ) (hF : Monotone F) (σ : ℝ) (hσ : 0 ≤ σ)
    (h : TargetGoodBrackets (fun X => F X/(X : ℝ)) σ) :
    Tendsto (fun X => F X/(X : ℝ)) atTop (𝓝 σ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε/4
  let δ : ℝ := min 1 (ε/(4*(σ+1)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hden : 0 < 4*(σ+1) := by linarith
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε/(4*(σ+1)) := min_le_right _ _
  have hσδ : σ*δ ≤ ε/4 := by
    have hh := (le_div_iff₀ hden).mp hδ2
    nlinarith only [hh,hδ.le]
  have hηδ : η*δ ≤ η := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 hη.le
  obtain ⟨R,hR⟩ := h η hη δ hδ 1
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨A,B,_,ha,hax,hxb,hca,hcb,hea,heb⟩ := hR X hX
  have ht := NORMALIZED_PREFIX_BRACKET F hF hσ hη.le
    A X B ha hax hxb hca hcb hea.le heb.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  dsimp [η] at ht hηδ
  constructor <;> linarith only [ht.1,ht.2,hσδ,hηδ,hε]

theorem SLOW_OSCILLATION_LIMIT_OF_GOOD_BRACKETS
    (f : ℕ → ℝ) (b : ℝ) (ho : RelativeSlowOscillation f)
    (h : TargetGoodBrackets f b) : Tendsto f atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,K,hK⟩ := ho (ε/2) (by linarith)
  obtain ⟨R,hR⟩ := h (ε/2) (by linarith) δ hδ K
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨A,B,hKA,ha,hax,hxb,hca,hcb,hea,heb⟩ := hR X hX
  have hnear := hK A X hKA hax hca
  have htarget : dist (f A) b < ε/2 := by simpa only [Real.dist_eq] using hea
  exact (dist_triangle (f X) (f A) b).trans_lt (by linarith)

def CesaroGramRoot (M : HausdorffMomentData) (cut : ℕ → ℕ) : Prop :=
  CesaroZero (packedGramEnergy M cut)

theorem CESARO_GRAM_TO_FOUR_QUALITATIVE_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS _
    (movingGramEnergy_nonneg cut (packedMoment (globalRepairedTower U AX P))
      (packedTarget (globalRepairedTower U AX P))) h
  exact COFINAL_GRAM_TO_FOUR_LITERAL_CHALLENGERS U AX P cut hc hs
    (RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL _ hb)

theorem CESARO_GRAM_TO_FULL_AFFINE_CORRELATION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    AffineNormalizedCorrelationSector := by
  let M := globalRepairedTower U AX P
  have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  intro S hS
  have hp := GRAM_GOOD_BRACKETS_TO_COORDINATE_BRACKETS M cut hc hb (packedAffineIndex S)
  have hp' : TargetGoodBrackets (fun X => S.weightedCorrelation X / (X : ℝ))
      S.singularSeries := by
    simpa only [M, packedAffineValue U AX P S hS, packedAffineTarget U AX P S hS] using hp
  exact MONOTONE_PREFIX_LIMIT_OF_GOOD_BRACKETS S.weightedCorrelation
    (weightedCorrelation_monotone S) S.singularSeries
    (AffineSingularSeriesPositivityV33.ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
      S hS.2.2 (hs S hS)).le hp'

theorem CESARO_GRAM_AND_SLOW_OSCILLATION_TO_SHARP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (ho : OnePointSlowOscillation P)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL := by
  let M := globalRepairedTower U AX P
  have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  apply (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mpr
  intro m
  have hp := GRAM_GOOD_BRACKETS_TO_COORDINATE_BRACKETS M cut hc hb (4*m+1)
  have hp' : TargetGoodBrackets (P.task m).primeStatistic (P.task m).zeroStatistic := by
    simpa only [M, packed_onepoint_value U AX P, packed_onepoint_target U AX P] using hp
  exact SLOW_OSCILLATION_LIMIT_OF_GOOD_BRACKETS _ _ (ho m) hp'

/-- The averaged root reaches all six sectors under the explicit signed
oscillation provider. Full master convergence conversely implies the
averaged root without using that provider. -/
theorem NATIVE_CAYLEY_MASTER_IFF_CESARO_GRAM_OF_SLOW_OSCILLATION
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) (ho : OnePointSlowOscillation P) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      CesaroGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  constructor
  · intro h
    exact FULL_ZERO_TO_CESARO_ZERO _
      ((NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO U P cut hc).mp h)
  · intro h
    have hs := NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    have hRG := CESARO_GRAM_TO_FOUR_QUALITATIVE_CHALLENGERS U AX P cut hc hs h
    have ha := CESARO_GRAM_TO_FULL_AFFINE_CORRELATION U AX P cut hc hs h
    have ht := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL ha
      NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
    have hone := (SHARP_LIFT_IFF_LITERAL_AHVRPNT).mpr
      (CESARO_GRAM_AND_SLOW_OSCILLATION_TO_SHARP U AX P cut hc ho h)
    intro s
    cases s with
    | zeroLine => exact (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
        AX.AX_CAYLEY_STRUCTURAL U).mp hRG.1
    | onePoint => exact hone
    | affineCorrelation => exact AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr ⟨hs,ha⟩
    | affineTail => exact ht
    | twinPair => exact AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp (AFFINE_TAIL_TO_TWIN_PRIME ht)
    | goldbachReflection =>
      have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS
        (packedGramEnergy (globalRepairedTower U AX P) cut)
        (movingGramEnergy_nonneg cut (packedMoment (globalRepairedTower U AX P))
          (packedTarget (globalRepairedTower U AX P))) h
      obtain ⟨φ,hφ,hp⟩ := (COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE _ cut hc).mp
        (RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL _ hb)
      have hg := hp 3
      simp only [packed_goldbach_moment U AX P, packed_goldbach_target U AX P] at hg
      exact CofinalLiteralEdges.GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE φ hφ hg

theorem NATIVE_CAYLEY_CESARO_GRAM_AND_OSCILLATION_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) (ho : OnePointSlowOscillation P)
    (h : CesaroGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((NATIVE_CAYLEY_MASTER_IFF_CESARO_GRAM_OF_SLOW_OSCILLATION U P cut hc ho).mpr h)

#print axioms EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE
#print axioms CESARO_GRAM_TO_FULL_AFFINE_CORRELATION
#print axioms CESARO_GRAM_AND_SLOW_OSCILLATION_TO_SHARP
#print axioms NATIVE_CAYLEY_MASTER_IFF_CESARO_GRAM_OF_SLOW_OSCILLATION

end MasterPackage.IndependentCesaroMasterEdges
