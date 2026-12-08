import MasterPackage.IndependentCofinalSharpDuality_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentStatisticalSharpEdges

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentOnePointTauberian
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open OnePointSectorGPRib NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Averaged Gram smallness yields STATISTICAL reconstruction for every
literal compact test. For each fixed test and epsilon, the proportion of
cutoffs with error >= epsilon tends to zero. This is stronger than merely
one cofinal good subsequence and is weaker than ordinary sharp AHVRPNT.
-/

def exceptionIndicator (f : ℕ → ℝ) (b ε : ℝ) (r : ℕ) : ℝ :=
  if ε ≤ dist (f r) b then 1 else 0

def StatisticalLimit (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → CesaroZero (exceptionIndicator f b ε)

theorem exceptionIndicator_nonneg (f : ℕ → ℝ) (b ε : ℝ) (r : ℕ) :
    0 ≤ exceptionIndicator f b ε r := by
  unfold exceptionIndicator
  split_ifs <;> norm_num

def earlyIndicator (R r : ℕ) : ℝ := if r < R then 1 else 0

theorem earlyIndicator_tendsto_zero (R : ℕ) :
    Tendsto (earlyIndicator R) atTop (𝓝 0) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
  filter_upwards [eventually_ge_atTop R] with r hr
  simp [earlyIndicator, not_lt_of_ge hr]

theorem prefixMean_add (f g : ℕ → ℝ) (X : ℕ) :
    prefixMean (fun r => f r + g r) X = prefixMean f X + prefixMean g X := by
  unfold prefixMean
  rw [Finset.sum_add_distrib, add_div]

theorem prefixMean_div_const (f : ℕ → ℝ) (c : ℝ) (X : ℕ) :
    prefixMean (fun r => f r/c) X = prefixMean f X / c := by
  unfold prefixMean
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

theorem prefixMean_mono {f g : ℕ → ℝ} (h : ∀ r, f r ≤ g r) (X : ℕ) :
    prefixMean f X ≤ prefixMean g X := by
  unfold prefixMean
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun r _ => h r)) (by positivity)

/-- Markov-type receiving theorem: if sufficiently late exceptions
force a positive scalar loss c, the exception density vanishes under
Cesaro convergence of the nonnegative loss. -/
theorem STATISTICAL_LIMIT_OF_EVENTUAL_ENERGY_GATE
    (E f : ℕ → ℝ) (b : ℝ) (hE : ∀ r, 0 ≤ E r) (hMean : CesaroZero E)
    (hGate : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ,
      ∀ r : ℕ, R ≤ r → E r < c → dist (f r) b < ε) :
    StatisticalLimit f b := by
  intro ε hε
  obtain ⟨c,hc,R,hR⟩ := hGate ε hε
  have hpoint (r : ℕ) : exceptionIndicator f b ε r ≤ E r/c + earlyIndicator R r := by
    unfold exceptionIndicator
    split_ifs with hbad
    · by_cases hr : r < R
      · simp only [earlyIndicator, if_pos hr]
        linarith [div_nonneg (hE r) hc.le]
      · simp only [earlyIndicator, if_neg hr, add_zero]
        have hfloor : c ≤ E r := by
          by_contra! hsmall
          exact (not_lt_of_ge hbad) (hR r (le_of_not_gt hr) hsmall)
        exact (le_div_iff₀ hc).mpr (by simpa using hfloor)
    · exact add_nonneg (div_nonneg (hE r) hc.le) (by unfold earlyIndicator; split_ifs <;> norm_num)
  have hearly : CesaroZero (earlyIndicator R) :=
    FULL_ZERO_TO_CESARO_ZERO _ (earlyIndicator_tendsto_zero R)
  have he : Tendsto (fun X => prefixMean E X/c + prefixMean (earlyIndicator R) X)
      atTop (𝓝 (0 : ℝ)) := by
    have hm : Tendsto (prefixMean E) atTop (𝓝 0) := hMean
    have ht : Tendsto (prefixMean (earlyIndicator R)) atTop (𝓝 0) := hearly
    simpa only [zero_div, zero_add] using (hm.div_const c).add ht
  change Tendsto (prefixMean (exceptionIndicator f b ε)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at he ⊢
  intro η hη
  obtain ⟨K,hK⟩ := he η hη
  refine ⟨K, fun X hX => ?_⟩
  have h := prefixMean_mono hpoint X
  rw [prefixMean_add, prefixMean_div_const] at h
  have hK' := hK X hX
  rw [Real.dist_eq, sub_zero] at hK'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (prefixMean_nonneg _ (exceptionIndicator_nonneg f b ε) X)]
  exact h.trans_lt ((le_abs_self _).trans_lt hK')

/-- Quantitative gate for EVERY literal sharp task, not only the countable
chosen chart: use the approximation provider and a single packed coordinate. -/
theorem GRAM_THRESHOLD_FOR_ANY_SHARP_TASK
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (T : PrimitiveSharpTask)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      packedGramEnergy (globalRepairedTower U AX P) cut r < c →
      dist (T.primeStatistic r) T.zeroStatistic < ε := by
  have he : 0 < ε/3 := by linarith
  obtain ⟨m,A,hA,hZ⟩ := P.approximate T (ε/3) he
  obtain ⟨c,hc0,B,hB⟩ :=
    EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE
      (globalRepairedTower U AX P) cut hc (4*m+1) (ε/3) he
  refine ⟨c,hc0,max A B, ?_⟩
  intro r hr hsmall
  have h1 := hA r ((le_max_left _ _).trans hr)
  have h2 := hB r ((le_max_right _ _).trans hr) hsmall
  rw [packed_onepoint_value U AX P, packed_onepoint_target U AX P] at h2
  have h2' : dist ((P.task m).primeStatistic r) ((P.task m).zeroStatistic) < ε/3 := by
    simpa only [Real.dist_eq] using h2
  have ht1 := dist_triangle (T.primeStatistic r)
    ((P.task m).primeStatistic r) T.zeroStatistic
  have ht2 := dist_triangle ((P.task m).primeStatistic r)
    ((P.task m).zeroStatistic) T.zeroStatistic
  linarith only [ht1,ht2,h1,h2',hZ]

def StatisticalSharpReconstruction : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ f : TestFunction,
      StatisticalLimit (fun X => primeStatistic χ X f) (zeroStatistic χ f)

theorem CESARO_GRAM_TO_STATISTICAL_SHARP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    StatisticalSharpReconstruction := by
  intro q _ χ hp f
  let T : PrimitiveSharpTask := ⟨q,NeZero.ne q,χ,hp,f⟩
  have ht : StatisticalLimit T.primeStatistic T.zeroStatistic := by
    apply STATISTICAL_LIMIT_OF_EVENTUAL_ENERGY_GATE
      (packedGramEnergy (globalRepairedTower U AX P) cut) _ _
      (movingGramEnergy_nonneg cut (packedMoment (globalRepairedTower U AX P))
        (packedTarget (globalRepairedTower U AX P))) h
    exact GRAM_THRESHOLD_FOR_ANY_SHARP_TASK U AX P cut hc T
  simpa only [T, PrimitiveSharpTask.primeStatistic,
    PrimitiveSharpTask.zeroStatistic, sharpPrimeStatistic, sharpZeroStatistic] using ht

theorem NATIVE_CAYLEY_CESARO_GRAM_TO_FIVE_CHALLENGERS_AND_STATISTICAL_SHARP
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : CesaroGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_HARDY_LITTLEWOOD ∧ CHALLENGER_TWIN_PRIME ∧
      CHALLENGER_STRONG_GOLDBACH ∧ StatisticalSharpReconstruction := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  have hs := AffineSingularSeriesConvergenceV34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
  have h4 := CESARO_GRAM_TO_FOUR_QUALITATIVE_CHALLENGERS U AX P cut hc hs h
  have ha := CESARO_GRAM_TO_FULL_AFFINE_CORRELATION U AX P cut hc hs h
  have hAffine : ArithmeticSpecialisations.AffineSector :=
    AffineCorrelationSectorGPRib.AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr ⟨hs,ha⟩
  exact ⟨h4.1,h4.2.1,ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT hAffine,
    h4.2.2.1,h4.2.2.2,CESARO_GRAM_TO_STATISTICAL_SHARP U AX P cut hc h⟩

#print axioms STATISTICAL_LIMIT_OF_EVENTUAL_ENERGY_GATE
#print axioms GRAM_THRESHOLD_FOR_ANY_SHARP_TASK
#print axioms CESARO_GRAM_TO_STATISTICAL_SHARP
#print axioms NATIVE_CAYLEY_CESARO_GRAM_TO_FIVE_CHALLENGERS_AND_STATISTICAL_SHARP

end MasterPackage.IndependentStatisticalSharpEdges
