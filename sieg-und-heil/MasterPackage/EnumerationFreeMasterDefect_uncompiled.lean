import MasterPackage.DiagonalDefectEdges_uncompiled
import MasterPackage.CofinalPositiveCorrelation_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.EnumerationFreeMasterDefect

open LanglandsAssembly SectorIdentity
open UniversalCayleyDefectSupremum
open GPTraceMomentRib GoldbachSectorGPRib AffineCorrelationSectorGPRib
open ChallengerDefinitions ArithmeticSpecialisations AffineTailTwinReductionV30
open AffineSingularSeriesConvergenceV34
open DiagonalDefectEdges CofinalPositiveCorrelation

/-!
SOURCE ONLY — UNCOMPILED.
An enumeration-free spectral scalar plus arithmetic prefix defects yields
a common cofinal master criterion. A one-sided deficit further weakens the
affine requirement: the exact singular series is used as a positive target
scale, not as a required limit.
The affine systems are still countably coded by the existing Encodable code.
There is no zero-line enumeration or one-point/Herglotz provider.
V32/V33/V34 are upstream source dependencies with their own evidence boundary.
-/

/-- Exact two-parameter scalar: native universal Cayley supremum, Goldbach
prefix defect and finite sum of affine coordinate errors. -/
def ExactMasterDefect (U : UniversalCompletedLFamily) (k X : ℕ) : ℝ :=
  diagonalDefect (universalCayleyDefectSup U) goldbachPrefixIndicator 1
    affineCorrelationTraceValue affineCorrelationTraceTarget k X

def ExactMasterSmallness (U : UniversalCompletedLFamily) : Prop :=
  DiagonalSmallness (universalCayleyDefectSup U) goldbachPrefixIndicator 1
    affineCorrelationTraceValue affineCorrelationTraceTarget

/-- The one-sided affine error only penalizes falling below half the
singular series. Overshooting the target is harmless. -/
def affineLowerDeficit (m X : ℕ) : ℝ :=
  max 0 (affineCorrelationTraceTarget m / 2 - affineCorrelationTraceValue m X)

def LowerMasterDefect (U : UniversalCompletedLFamily) (k X : ℕ) : ℝ :=
  diagonalDefect (universalCayleyDefectSup U) goldbachPrefixIndicator 1
    affineLowerDeficit (fun _ => 0) k X

def LowerMasterSmallness (U : UniversalCompletedLFamily) : Prop :=
  DiagonalSmallness (universalCayleyDefectSup U) goldbachPrefixIndicator 1
    affineLowerDeficit (fun _ => 0)

theorem affineTraceTarget_nonneg (m : ℕ) :
    0 ≤ affineCorrelationTraceTarget m := by
  classical
  unfold affineCorrelationTraceTarget
  cases h : decodedCorrelationSystem m with
  | none => simp
  | some S =>
    by_cases hEligible : S.Eligible
    · simp only [if_pos hEligible]
      exact (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2.le
    · simp [hEligible]

theorem affineLowerDeficit_le_abs_error (m X : ℕ) :
    affineLowerDeficit m X ≤
      |affineCorrelationTraceValue m X - affineCorrelationTraceTarget m| := by
  unfold affineLowerDeficit
  apply max_le
  · exact abs_nonneg _
  · have ht := affineTraceTarget_nonneg m
    have ha := neg_le_abs (affineCorrelationTraceValue m X -
      affineCorrelationTraceTarget m)
    linarith

theorem EXACT_MASTER_SMALLNESS_TO_LOWER
    (U : UniversalCompletedLFamily) (h : ExactMasterSmallness U) :
    LowerMasterSmallness U := by
  intro k
  obtain ⟨X, hX, hD⟩ := h k
  refine ⟨X, hX, ?_⟩
  have hs : (∑ m ∈ Finset.range k, dist (affineLowerDeficit m X) 0) ≤
      ∑ m ∈ Finset.range k,
        dist (affineCorrelationTraceValue m X) (affineCorrelationTraceTarget m) := by
    apply Finset.sum_le_sum
    intro m _hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      unfold affineLowerDeficit
      exact le_max_left _ _), Real.dist_eq]
    exact affineLowerDeficit_le_abs_error m X
  unfold diagonalDefect at hD ⊢
  linarith

/-- Defect smallness along a cofinal sequence forces actual positive
correlation, with lower bound one quarter of the singular series. -/
theorem AFFINE_LOWER_DEFICIT_TO_COFINAL_POSITIVE
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : ∀ m : ℕ, Tendsto (fun j : ℕ => affineLowerDeficit m (φ j))
      atTop (𝓝 (0 : ℝ))) :
    AllAffineCofinalPositive := by
  intro S hEligible
  let m := affineCorrelationTaskCode S
  have hσ := (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2
  have ht : affineCorrelationTraceTarget m = S.singularSeries := by
    classical
    simp [m, affineCorrelationTraceTarget, hEligible]
  have hv (X : ℕ) : affineCorrelationTraceValue m X =
      S.weightedCorrelation X / (X : ℝ) := by
    classical
    simp [m, affineCorrelationTraceValue, hEligible]
  refine ⟨S.singularSeries / 4, by linarith, ?_⟩
  intro R
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (h m))
    (S.singularSeries / 4) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  let j := max J K
  refine ⟨φ j, hK j (le_max_right _ _), ?_⟩
  have hd := hJ j (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hd
  have hb : affineCorrelationTraceTarget m / 2 -
      affineCorrelationTraceValue m (φ j) ≤ affineLowerDeficit m (φ j) := by
    unfold affineLowerDeficit
    exact le_max_right _ _
  rw [ht, hv] at hb
  linarith [le_abs_self (affineLowerDeficit m (φ j))]

/-- Cofinal Goldbach prefix validity is all-range, not merely eventual
Goldbach. -/
theorem goldbach_sector_of_cofinal_prefix
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j : ℕ => goldbachPrefixIndicator (φ j))
      atTop (𝓝 (1 : ℝ))) : GoldbachAllRangeWeightedPositiveSector := by
  intro N h4 he
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp h) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) N)
  let j := max J K
  have hNj : N ≤ φ j := hK j (le_max_right _ _)
  have hd := hJ j (le_max_left _ _)
  have hv : GoldbachValidUpTo (φ j) := by
    by_contra hn
    have hz : goldbachPrefixIndicator (φ j) = 0 := by
      simp [goldbachPrefixIndicator, hn]
    rw [hz] at hd
    norm_num [Real.dist_eq] at hd
  exact hv N hNj h4 he

/-- One-sided diagonal scalar root: all four qualitative challengers,
without the old zero enumeration or interpolation and with no exact
affine limit assumed. -/
theorem LOWER_MASTER_DEFECT_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (h : LowerMasterSmallness U) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  obtain ⟨hz, φ, hφ, hGold, hAffine⟩ :=
    DIAGONAL_SMALLNESS_TO_COFINAL (universalCayleyDefectSup U)
      (universalCayleyDefectSup_nonneg U) goldbachPrefixIndicator 1
      affineLowerDeficit (fun _ => 0) h
  have hPos := AFFINE_LOWER_DEFICIT_TO_COFINAL_POSITIVE φ hφ hAffine
  exact ⟨(UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mpr hz,
    COFINAL_POSITIVE_CORRELATION_TO_DICKSON hPos,
    COFINAL_POSITIVE_CORRELATION_TO_TPC
      (hPos (pairPattern 2).toAffineSystem twinPair_eligible),
    GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      (goldbach_sector_of_cofinal_prefix φ hφ hGold)⟩

theorem EXACT_MASTER_DEFECT_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (h : ExactMasterSmallness U) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH :=
  LOWER_MASTER_DEFECT_TO_FOUR_CHALLENGERS U
    (EXACT_MASTER_SMALLNESS_TO_LOWER U h)

/-- The literal full GP affine law, Universal RH, and all-range weighted
Goldbach provide the exact diagonal criterion. This is a sufficient
direction; the cofinal criterion does not imply full Hardy–Littlewood. -/
theorem EXACT_MASTER_SMALLNESS_OF_FULL_LAWS
    (U : UniversalCompletedLFamily)
    (hRH : CHALLENGER_UNIVERSAL_RH U)
    (hAffine : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation)
    (hGold : GoldbachAllRangeWeightedPositiveSector) :
    ExactMasterSmallness U := by
  unfold ExactMasterSmallness
  rw [(UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mp hRH]
  apply DIAGONAL_SMALLNESS_OF_COFINAL goldbachPrefixIndicator 1
    affineCorrelationTraceValue affineCorrelationTraceTarget id tendsto_id
  · have hg := GOLDBACH_SECTOR_TO_PREFIX_TRACE hGold 0
    simpa [goldbachPrefixTraceData] using hg
  · intro m
    simpa [affineCorrelationTraceData] using hAffine m

#print axioms EXACT_MASTER_SMALLNESS_TO_LOWER
#print axioms AFFINE_LOWER_DEFICIT_TO_COFINAL_POSITIVE
#print axioms LOWER_MASTER_DEFECT_TO_FOUR_CHALLENGERS
#print axioms EXACT_MASTER_DEFECT_TO_FOUR_CHALLENGERS
#print axioms EXACT_MASTER_SMALLNESS_OF_FULL_LAWS

end MasterPackage.EnumerationFreeMasterDefect
