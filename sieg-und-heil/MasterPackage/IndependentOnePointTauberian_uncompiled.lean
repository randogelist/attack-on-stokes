import MasterPackage.IndependentRelativeMeshTauberian_uncompiled
import MasterPackage.CofinalLiteralEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentOnePointTauberian

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentCofinalGramEdges IndependentMovingGramRoot
open IndependentRelativeMeshTauberian
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30 AffineSingularSeriesConvergenceV34
open NativeCayleyMinimalAX OnePointSectorGPRib GoldbachSectorGPRib

/-! UNCOMPILED. Signed sharp statistics do not have monotone prefix mass.
Relative slow oscillation supplies the additional transfer from a fine
cofinal mesh. Its validity for the actual sharp responses is OPEN. -/

def RelativeSlowOscillation (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℕ,
    ∀ A X : ℕ, R ≤ A → A ≤ X → (1-δ)*(X : ℝ) ≤ (A : ℝ) →
      dist (f X) (f A) < ε

theorem RELATIVE_SLOW_OSCILLATION_TRANSFERS_MESH_LIMIT
    (f : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hm : RelativeBracketingMesh φ) (ho : RelativeSlowOscillation f)
    (b : ℝ) (h : Tendsto (fun j => f (φ j)) atTop (𝓝 b)) :
    Tendsto f atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, A0, hA0⟩ := ho (ε/2) (by linarith)
  obtain ⟨J1, hJ1⟩ := (Metric.tendsto_atTop.mp h) (ε/2) (by linarith)
  obtain ⟨J2, hJ2⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) A0)
  obtain ⟨R, hR⟩ := hm δ hδ (max J1 J2)
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨j, k, hj, hk, ha, hax, hxb, hca, hcb⟩ := hR X hX
  have hcut : A0 ≤ φ j := hJ2 j ((le_max_right _ _).trans hj)
  have he := hA0 (φ j) X hcut hax hca
  have hjerr := hJ1 j ((le_max_left _ _).trans hj)
  exact (dist_triangle (f X) (f (φ j)) b).trans_lt (by linarith)

def EventualReciprocalIncrements (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ,
    ∀ n : ℕ, R ≤ n →
      dist (f (n+1)) (f n) ≤ C/((n : ℝ)+1)

theorem RECIPROCAL_INCREMENT_BLOCK_BOUND
    (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (R A : ℕ) (hRA : R ≤ A)
    (hstep : ∀ n : ℕ, R ≤ n → dist (f (n+1)) (f n) ≤ C/((n : ℝ)+1)) :
    ∀ k : ℕ, dist (f (A+k)) (f A) ≤ (k : ℝ)*(C/((A : ℝ)+1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hAk : R ≤ A+k := hRA.trans (by omega)
    have hAr : (A : ℝ) ≤ ((A+k : ℕ) : ℝ) := by
      exact_mod_cast (show A ≤ A+k by omega)
    have hAreal := add_le_add_right hAr (1 : ℝ)
    have hstep' : dist (f (A+k+1)) (f (A+k)) ≤ C/((A : ℝ)+1) :=
      (hstep (A+k) hAk).trans
        (div_le_div_of_nonneg_left hC (by positivity) hAreal)
    rw [Nat.add_succ, Nat.cast_succ]
    calc
      _ ≤ dist (f (A+k+1)) (f (A+k)) + dist (f (A+k)) (f A) :=
        dist_triangle _ _ _
      _ ≤ C/((A : ℝ)+1) + (k : ℝ)*(C/((A : ℝ)+1)) := add_le_add hstep' ih
      _ = _ := by ring

theorem RECIPROCAL_INCREMENTS_IMPLY_RELATIVE_SLOW_OSCILLATION
    (f : ℕ → ℝ) (h : EventualReciprocalIncrements f) :
    RelativeSlowOscillation f := by
  obtain ⟨C, hC, R, hstep⟩ := h
  intro ε hε
  let δ : ℝ := min (1/2) (ε/(4*(C+1)))
  have hden : 0 < 4*(C+1) := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδhalf : δ ≤ 1/2 := min_le_left _ _
  have hδeps : δ ≤ ε/(4*(C+1)) := min_le_right _ _
  have hsmall : 2*C*δ < ε := by
    have hh := (le_div_iff₀ hden).mp hδeps
    nlinarith only [hh, hδ, hε]
  refine ⟨δ, hδ, R, ?_⟩
  intro A X hRA hAX hclose
  have hAden : 0 < (A : ℝ)+1 := by positivity
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  have hXle : (X : ℝ) ≤ 2*((A : ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_right hδhalf hX0
    nlinarith only [hh, hclose]
  have hrel : (X : ℝ)-(A : ℝ) ≤ 2*δ*((A : ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left hXle hδ.le
    nlinarith only [hh, hclose]
  have hblock := RECIPROCAL_INCREMENT_BLOCK_BOUND f C hC R A hRA hstep (X-A)
  rw [show A+(X-A) = X by omega, Nat.cast_sub hAX] at hblock
  have hupper : ((X : ℝ)-(A : ℝ))*(C/((A : ℝ)+1)) ≤ 2*C*δ := by
    have hh := mul_le_mul_of_nonneg_left hrel hC
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hAden).mpr
    nlinarith only [hh]
  exact hblock.trans_lt (hupper.trans_lt hsmall)

def OnePointSlowOscillation (P : ApproximateSharpPresentation) : Prop :=
  ∀ m : ℕ, RelativeSlowOscillation (P.task m).primeStatistic

def OnePointReciprocalIncrements (P : ApproximateSharpPresentation) : Prop :=
  ∀ m : ℕ, EventualReciprocalIncrements (P.task m).primeStatistic

theorem ONE_POINT_RECIPROCAL_TO_SLOW_OSCILLATION
    (P : ApproximateSharpPresentation) (h : OnePointReciprocalIncrements P) :
    OnePointSlowOscillation P :=
  fun m => RECIPROCAL_INCREMENTS_IMPLY_RELATIVE_SLOW_OSCILLATION _ (h m)

theorem packed_onepoint_value (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) (r m : ℕ) :
    packedMoment (globalRepairedTower U AX P) r (4*m+1) =
      (P.task m).primeStatistic r := by
  have hm : (4*m+1) % 4 = 1 := by omega
  have hd : (4*m+1) / 4 = m := by omega
  unfold packedMoment
  simp only [rootSector, hm, hd, Nat.one_ne_zero, if_false, if_true]
  rfl

theorem packed_onepoint_target (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) (m : ℕ) :
    packedTarget (globalRepairedTower U AX P) (4*m+1) =
      (P.task m).zeroStatistic := by
  have hm : (4*m+1) % 4 = 1 := by omega
  have hd : (4*m+1) / 4 = m := by omega
  unfold packedTarget
  simp only [rootSector, hm, hd, Nat.one_ne_zero, if_false, if_true]
  rfl

theorem GRAM_MESH_ZERO_TO_COUNTABLE_SHARP_CONVERGENCE
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut φ : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hφ : Tendsto φ atTop atTop)
    (hm : RelativeBracketingMesh φ) (ho : OnePointSlowOscillation P)
    (h : Tendsto (fun j => packedGramEnergy (globalRepairedTower U AX P) cut (φ j))
      atTop (𝓝 0)) :
    CountableSharpConvergence P := by
  have hcoord := MOVING_GRAM_ZERO_TO_COORDINATES (cut ∘ φ) (hc.comp hφ)
    (fun j => packedMoment (globalRepairedTower U AX P) (φ j))
    (packedTarget (globalRepairedTower U AX P)) h
  intro m
  have hsample := hcoord (4*m+1)
  simp only [packed_onepoint_value U AX P, packed_onepoint_target U AX P] at hsample
  exact RELATIVE_SLOW_OSCILLATION_TRANSFERS_MESH_LIMIT _
    φ hφ hm (ho m) _ hsample

theorem GRAM_MESH_ZERO_TO_LITERAL_AHVRPNT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut φ : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hφ : Tendsto φ atTop atTop)
    (hm : RelativeBracketingMesh φ) (ho : OnePointSlowOscillation P)
    (h : Tendsto (fun j => packedGramEnergy (globalRepairedTower U AX P) cut (φ j))
      atTop (𝓝 0)) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mpr
    (GRAM_MESH_ZERO_TO_COUNTABLE_SHARP_CONVERGENCE U AX P cut φ hc hφ hm ho h)

theorem GRAM_MESH_ZERO_AND_SLOW_OSCILLATION_TO_MASTER
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut φ : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hφ : Tendsto φ atTop atTop)
    (hm : RelativeBracketingMesh φ) (ho : OnePointSlowOscillation P)
    (hs : AffineSingularSeriesSector) (strip : AffinePrimePowerStrippingProvider)
    (h : Tendsto (fun j => packedGramEnergy (globalRepairedTower U AX P) cut (φ j))
      atTop (𝓝 0)) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX := by
  have hlate := ARBITRARILY_LATE_SMALL_OF_COFINAL_ZERO
    (packedGramEnergy (globalRepairedTower U AX P) cut) φ hφ h
  have hRG := COFINAL_GRAM_SMALLNESS_TO_RH_AND_GOLDBACH U AX P cut hc hlate
  have hCorr := GRAM_MESH_ZERO_TO_FULL_AFFINE_CORRELATION U AX P cut φ hc hφ hm hs h
  have hAff : AffineSector := AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr ⟨hs, hCorr⟩
  have hTail := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL hCorr strip
  have hTwin : TwinGPTailSector := AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
    (AFFINE_TAIL_TO_TWIN_PRIME hTail)
  have hOne := (SHARP_LIFT_IFF_LITERAL_AHVRPNT).mpr
    (GRAM_MESH_ZERO_TO_LITERAL_AHVRPNT U AX P cut φ hc hφ hm ho h)
  have hcoord := MOVING_GRAM_ZERO_TO_COORDINATES (cut ∘ φ) (hc.comp hφ)
    (fun j => packedMoment (globalRepairedTower U AX P) (φ j))
    (packedTarget (globalRepairedTower U AX P)) h
  have hGoldLim := hcoord 3
  simp only [packed_goldbach_moment U AX P, packed_goldbach_target U AX P] at hGoldLim
  have hGold := CofinalLiteralEdges.GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE φ hφ hGoldLim
  intro s
  cases s with
  | zeroLine => exact (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      AX.AX_CAYLEY_STRUCTURAL U).mp hRG.1
  | onePoint => exact hOne
  | affineCorrelation => exact hAff
  | affineTail => exact hTail
  | twinPair => exact hTwin
  | goldbachReflection => exact hGold

theorem NATIVE_CAYLEY_GRAM_MESH_AND_RECIPROCAL_INCREMENTS_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut φ : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hφ : Tendsto φ atTop atTop) (hm : RelativeBracketingMesh φ)
    (ho : OnePointReciprocalIncrements P)
    (h : Tendsto (fun j => packedGramEnergy
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut (φ j))
      atTop (𝓝 0)) : CHALLENGERS U := by
  apply MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  exact GRAM_MESH_ZERO_AND_SLOW_OSCILLATION_TO_MASTER U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P cut φ hc hφ hm (ONE_POINT_RECIPROCAL_TO_SLOW_OSCILLATION P ho)
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE h

#print axioms RECIPROCAL_INCREMENT_BLOCK_BOUND
#print axioms RECIPROCAL_INCREMENTS_IMPLY_RELATIVE_SLOW_OSCILLATION
#print axioms GRAM_MESH_ZERO_TO_LITERAL_AHVRPNT
#print axioms NATIVE_CAYLEY_GRAM_MESH_AND_RECIPROCAL_INCREMENTS_TO_CHALLENGERS

end MasterPackage.IndependentOnePointTauberian
