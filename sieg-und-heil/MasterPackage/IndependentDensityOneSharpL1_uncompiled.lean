import MasterPackage.IndependentDensityOneDiagonal_uncompiled
import MasterPackage.IndependentCofinalSharpDuality_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace MasterPackage.IndependentDensityOneSharpL1

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentityMinimal MomentBKQRRib OnePointSectorGPRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentOnePointTauberian
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open IndependentCofinalSharpDuality IndependentDensityOneDiagonal

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
One common density-one set supports ordinary convergence of all packed
coordinates and all literal sharp tests. Banach-Steinhaus on a covering
sequence provides local L1 bounds on the WHOLE good set, not just a
further sparse subsequence.
-/

def CoordinateLimitOn (M : HausdorffMomentData) (G : Set ℕ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → r ∈ G →
    dist (packedMoment M r n) (packedTarget M n) < ε

def SharpLimitOn (G : Set ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ f : TestFunction, ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r → r ∈ G →
        dist (primeStatistic χ r f) (zeroStatistic χ f) < ε

def LocalL1On {q : ℕ} (χ : DirichletCharacter ℂ q) (G : Set ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℕ, r ∈ G → localL1 (approxResponse χ r) T ≤ C

theorem COORDINATE_LIMIT_ON_OF_GRAM_VANISHES_ON
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (G : Set ℕ) (h : VanishesAlong (packedGramEnergy M cut) G) :
    CoordinateLimitOn M G := by
  intro n ε hε
  obtain ⟨c,hc0,A,hA⟩ :=
    EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE M cut hc n ε hε
  obtain ⟨B,hB⟩ := h c hc0
  refine ⟨max A B, ?_⟩
  intro r hr hg
  have ha := hA r ((le_max_left _ _).trans hr)
    (hB r ((le_max_right _ _).trans hr) hg)
  simpa only [Real.dist_eq] using ha

theorem COORDINATE_LIMIT_ON_TO_SHARP_LIMIT_ON
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (G : Set ℕ)
    (h : CoordinateLimitOn (globalRepairedTower U AX P) G) :
    SharpLimitOn G := by
  intro q _ χ hp f ε hε
  let T : PrimitiveSharpTask := ⟨q,NeZero.ne q,χ,hp,f⟩
  have he : 0 < ε/3 := by linarith
  obtain ⟨m,A,hA,hZ⟩ := P.approximate T (ε/3) he
  obtain ⟨B,hB⟩ := h (4*m+1) (ε/3) he
  refine ⟨max A B, ?_⟩
  intro r hr hg
  have h1 := hA r ((le_max_left _ _).trans hr)
  have h2 := hB r ((le_max_right _ _).trans hr) hg
  rw [packed_onepoint_value U AX P,packed_onepoint_target U AX P] at h2
  have ht1 := dist_triangle (T.primeStatistic r) ((P.task m).primeStatistic r) T.zeroStatistic
  have ht2 := dist_triangle ((P.task m).primeStatistic r) ((P.task m).zeroStatistic) T.zeroStatistic
  have ht : dist (T.primeStatistic r) T.zeroStatistic < ε := by
    linarith only [h1,h2,hZ,ht1,ht2]
  simpa only [T,PrimitiveSharpTask.primeStatistic,PrimitiveSharpTask.zeroStatistic,
    sharpPrimeStatistic,sharpZeroStatistic] using ht

theorem SHARP_LIMIT_ON_TO_ALONG
    (G : Set ℕ) (h : SharpLimitOn G)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hg : ∀ j, φ j ∈ G) :
    CommonSharpAlong φ := by
  intro q _ χ hp f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := h q χ hp f ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  exact ⟨J,fun j hj => hR (φ j) (hJ j hj) (hg j)⟩

theorem DENSITY_ONE_SHARP_TO_LOCAL_L1_ON
    (G : Set ℕ) (hd : DensityOne G) (h : SharpLimitOn G) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → LocalL1On χ G := by
  obtain ⟨φ,hφ,hmem,hcover⟩ := DENSITY_ONE_COVERING_SEQUENCE G hd
  have hs := SHARP_LIMIT_ON_TO_ALONG G h φ hφ hmem
  intro q _ χ hp T hT
  obtain ⟨C,hC,hbound⟩ := COMMON_SHARP_TO_ALL_LOCAL_L1_ALONG φ hs q χ hp T hT
  refine ⟨C,hC, ?_⟩
  intro r hr
  have hb := hbound r
  rw [hcover r hr] at hb
  exact hb

/-- All conclusions use a single density-one set selected from the
master loss, independently of conductor, height window and test. -/
theorem CESARO_GRAM_TO_DENSITY_ONE_SHARP_AND_LOCAL_L1
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    ∃ G : Set ℕ, DensityOne G ∧
      VanishesAlong (packedGramEnergy (globalRepairedTower U AX P) cut) G ∧
      CoordinateLimitOn (globalRepairedTower U AX P) G ∧ SharpLimitOn G ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → LocalL1On χ G := by
  let M := globalRepairedTower U AX P
  obtain ⟨G,hd,hv⟩ := CESARO_ZERO_TO_COMMON_DENSITY_ONE_SET
    (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  have hcoord := COORDINATE_LIMIT_ON_OF_GRAM_VANISHES_ON M cut hc G hv
  have hsharp := COORDINATE_LIMIT_ON_TO_SHARP_LIMIT_ON U AX P G hcoord
  exact ⟨G,hd,hv,hcoord,hsharp,DENSITY_ONE_SHARP_TO_LOCAL_L1_ON G hd hsharp⟩

/-- Density-one local L1 boundedness implies statistical boundedness of
the local L1 norm at every fixed compact height window. -/
theorem DENSITY_ONE_LOCAL_L1_TO_STATISTICAL_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q) (G : Set ℕ)
    (hd : DensityOne G) (h : LocalL1On χ G) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
      CesaroZero (fun r => if C < localL1 (approxResponse χ r) T then 1 else 0) := by
  intro T hT
  obtain ⟨C,hC,hbound⟩ := h T hT
  refine ⟨C,hC, ?_⟩
  classical
  let f : ℕ → ℝ := fun r => if C < localL1 (approxResponse χ r) T then 1 else 0
  have hnon (r : ℕ) : 0 ≤ f r := by
    dsimp [f]
    split_ifs <;> norm_num
  have hdom (r : ℕ) : f r ≤ outsideIndicator G r := by
    by_cases hr : r ∈ G
    · simp [f,outsideIndicator,hr,not_lt_of_ge (hbound r hr)]
    · simp only [outsideIndicator,if_neg hr]
      dsimp [f]
      split_ifs <;> norm_num
  have ht : Tendsto (prefixMean (outsideIndicator G)) atTop (𝓝 0) := hd
  change Tendsto (prefixMean f) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨R,hR⟩ := ht ε hε
  refine ⟨R,fun r hr => ?_⟩
  have hsmall := hR r hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (outsideIndicator_nonneg G) r)] at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prefixMean_nonneg f hnon r)]
  exact (IndependentStatisticalSharpEdges.prefixMean_mono hdom r).trans_lt hsmall

#print axioms COORDINATE_LIMIT_ON_OF_GRAM_VANISHES_ON
#print axioms DENSITY_ONE_SHARP_TO_LOCAL_L1_ON
#print axioms CESARO_GRAM_TO_DENSITY_ONE_SHARP_AND_LOCAL_L1
#print axioms DENSITY_ONE_LOCAL_L1_TO_STATISTICAL_BOUND

end MasterPackage.IndependentDensityOneSharpL1
