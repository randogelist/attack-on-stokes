import MasterPackage.IndependentExponentialGapSharp_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentExponentialGapMaster

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentLiteralTestMaster IndependentCountableSharpTests
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open IndependentNormalizedMasterClosure IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentLogGapWindows IndependentLogGapMaster
open IndependentMovingWidthScalars
open IndependentExponentialGapScalars IndependentExponentialGapWindows
open IndependentExponentialGapSharp
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open IndependentCofinalGramEdges IndependentRelativeMeshTauberian
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30 AffineSingularSeriesConvergenceV34
open FinitePoissonMasterWindowEdges ArithmeticSpecialisations
open NativeCayleyMinimalAX GoldbachSectorGPRib

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
The actual retained-damping estimate allows full sharp convergence
from good windows at the scale sqrt(X)*exp(sqrt(log X))/(1+log X).
The affine and qualitative arithmetic transfer is unchanged. No rate
for the literal Gram loss, effective test enumeration, or certificate
of a conjecture is asserted. -/

theorem LOG_GAP_SCALE_LE_EXP_SCALE_EVENTUALLY :
    ∃ R : ℕ, ∀ A : ℕ, R≤A → gapScale A≤expGapScale A := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_atTop.1 logRoot_tendsto_atTop) 512)
  refine ⟨R,?_⟩
  intro A hA
  let u := logRoot A
  have hu : 512≤u := hR A hA
  have hu0 : 0≤u := by linarith
  have he : u/4≤Real.exp (u/4) := by
    linarith [Real.add_one_le_exp (u/4)]
  have hp := pow_le_pow_left₀ (show 0≤u/4 by positivity) he 4
  have hex : Real.exp (u/4)^4=Real.exp u := by
    rw [←Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  rw [hex] at hp
  have h4 : u^4≤256*Real.exp u := by nlinarith only [hp]
  have h3 := mul_le_mul_of_nonneg_right hu (show 0≤u^3 by positivity)
  have hu1 : 1≤u := by linarith
  have hu2 : 1≤u^2 := by
    have hh := mul_le_mul hu1 hu1 (by norm_num : (0:ℝ)≤1) hu0
    nlinarith only [hh]
  have hu3 := mul_le_mul_of_nonneg_right hu2 hu0
  have hpoly : u*(1+u^2)≤Real.exp u := by
    nlinarith only [h4,h3,hu3]
  unfold expGapScale
  apply le_min (gapScale_le_self A)
  unfold gapScale rawExpGap
  change Real.sqrt (A:ℝ)*u≤Real.sqrt (A:ℝ)*Real.exp u/(1+u^2)
  apply (le_div_iff₀ (by positivity : 0<1+u^2)).mpr
  have hh := mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg (A:ℝ))
  nlinarith only [hh]

theorem LOG_GAP_ZERO_IMPLIES_EXP_GAP_ZERO (f : ℕ → ℝ)
    (hf : ∀ n,0≤f n) (h : LogGapZero f) : ExpGapZero f := by
  obtain ⟨L,hL⟩ := eventually_log_ge_one
  obtain ⟨J,hJ⟩ := LOG_GAP_SCALE_LE_EXP_SCALE_EVENTUALLY
  change Tendsto (expScaledPrefix f) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨max R (max J (max 1 L)),?_⟩
  intro X hX
  have hRX := (le_max_left R _).trans hX
  have hrest := (le_max_right R _).trans hX
  have hJX := (le_max_left J _).trans hrest
  have hrest' := (le_max_right J _).trans hrest
  have hX1 : 1≤X := (le_max_left 1 L).trans hrest'
  have hl := hL X ((le_max_right 1 L).trans hrest')
  have hs := gapScale_pos X hX1 hl
  have hg := expGapScale_pos X hX1
  have hn : 0≤∑ n ∈ Finset.range (X+1),f n := Finset.sum_nonneg (fun n _ => hf n)
  have hbound : expScaledPrefix f X≤scaledPrefix f X :=
    div_le_div_of_nonneg_left hn hs (hJ X hJX)
  have hsmall := hR X hRX
  rw [Real.dist_eq,sub_zero] at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hn hg.le)]
  exact hbound.trans_lt ((le_abs_self _).trans_lt hsmall)

theorem EXP_GAP_ZERO_IMPLIES_CESARO_ZERO (f : ℕ → ℝ)
    (hf : ∀ n,0≤f n) (h : ExpGapZero f) : CesaroZero f := by
  change Tendsto (prefixMean f) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨max R 1,?_⟩
  intro X hX
  have hg := expGapScale_pos X ((le_max_right R 1).trans hX)
  have hn : 0≤∑ n ∈ Finset.range (X+1),f n := Finset.sum_nonneg (fun n _ => hf n)
  have hb : prefixMean f X≤expScaledPrefix f X :=
    div_le_div_of_nonneg_left hn hg
      ((expGapScale_le_self X).trans (by linarith))
  have hh := hR X ((le_max_left R 1).trans hX)
  rw [Real.dist_eq,sub_zero] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prefixMean_nonneg f hf X)]
  exact hb.trans_lt ((le_abs_self _).trans_lt hh)

/-- The selected-test family is fixed beforehand. Only after the
local modulus recovers its convergence do we construct the provider. -/
theorem NATIVE_LITERAL_EXP_GAP_BRACKETS_TO_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : ExpGapGoodBrackets
      (packedGramEnergy (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut)) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  have ht := EXP_GAP_BRACKETS_TO_SELECTED_TESTS U AX cut hc h
  let P := presentationOfLiteralTestConvergence ht
  have he : literalTestTower U AX=globalRepairedTower U AX P :=
    literalTestTower_eq_repaired U AX ht
  have hb := EXP_GAP_BRACKETS_TO_RELATIVE _ h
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

theorem NATIVE_LITERAL_EXP_GAP_BRACKETS_IFF_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    ExpGapGoodBrackets
      (packedGramEnergy (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) ↔
      MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS :=
  ⟨NATIVE_LITERAL_EXP_GAP_BRACKETS_TO_MASTER U cut hc,
    fun h => FULL_ZERO_TO_EXP_GAP_BRACKETS _
      ((NATIVE_LITERAL_TOWER_GRAM_ZERO_IFF_MASTER U cut hc).mpr h)⟩

def ExpGapGramRoot (M : HausdorffMomentData) (cut : ℕ → ℕ) : Prop :=
  ExpGapZero (packedGramEnergy M cut)

theorem NATIVE_LITERAL_EXP_GAP_GRAM_TO_MASTER
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : ExpGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS := by
  let M := literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  exact NATIVE_LITERAL_EXP_GAP_BRACKETS_TO_MASTER U cut hc
    (EXP_GAP_ZERO_TO_BRACKETS (packedGramEnergy M cut)
      (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h)

theorem NATIVE_LITERAL_EXP_GAP_GRAM_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : ExpGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    (NATIVE_LITERAL_EXP_GAP_GRAM_TO_MASTER U cut hc h)

theorem NATIVE_LITERAL_EXP_GAP_GRAM_TO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : ExpGapGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS)) ∧
      CHALLENGERS U := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  let M := literalTestTower U AX
  have hb := EXP_GAP_ZERO_TO_BRACKETS (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  have ht := EXP_GAP_BRACKETS_TO_SELECTED_TESTS U AX cut hc hb
  let P := presentationOfLiteralTestConvergence ht
  have he : literalTestTower U AX=globalRepairedTower U AX P :=
    literalTestTower_eq_repaired U AX ht
  rw [he]
  apply NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS U P
  exact (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).mp
    (NATIVE_LITERAL_EXP_GAP_BRACKETS_TO_MASTER U cut hc hb)

#print axioms LOG_GAP_ZERO_IMPLIES_EXP_GAP_ZERO
#print axioms EXP_GAP_ZERO_IMPLIES_CESARO_ZERO
#print axioms NATIVE_LITERAL_EXP_GAP_BRACKETS_IFF_MASTER
#print axioms NATIVE_LITERAL_EXP_GAP_GRAM_TO_MASTER_AND_CHALLENGERS

end MasterPackage.IndependentExponentialGapMaster
