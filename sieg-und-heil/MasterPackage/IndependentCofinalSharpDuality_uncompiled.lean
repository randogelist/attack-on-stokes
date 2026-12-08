import MasterPackage.IndependentCesaroMasterEdges_uncompiled
import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace MasterPackage.IndependentCofinalSharpDuality

open LanglandsAssembly
open AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentCofinalGramEdges IndependentOnePointTauberian
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open OnePointSectorGPRib NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A cofinal Gram root gives a single subsequence on which the actual sharp
reconstruction holds for every compact test and every primitive character.
Banach-Steinhaus then supplies genuine local L1 control of the literal
arithmetic responses ON THAT SUBSEQUENCE. This is not a full-cutoff bound.

The last section isolates the exact moving-abscissa increment, using
the already available fixed-abscissa arithmetic identity. No estimates
of its two terms are asserted.
-/

def CommonSharpAlong (φ : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ f : TestFunction,
      Tendsto (fun j => primeStatistic χ (φ j) f) atTop (𝓝 (zeroStatistic χ f))

def LocalL1Along {q : ℕ} (χ : DirichletCharacter ℂ q) (φ : ℕ → ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, localL1 (approxResponse χ (φ j)) T ≤ C

/-- The approximation provider remains useful on ANY cofinal cutoff
sequence; it need not supply all-cutoff convergence. -/
theorem ALL_TASKS_OF_COUNTABLE_SHARP_ALONG
    (P : ApproximateSharpPresentation)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : ∀ m : ℕ, Tendsto (fun j => (P.task m).primeStatistic (φ j))
      atTop (𝓝 (P.task m).zeroStatistic)) (T : PrimitiveSharpTask) :
    Tendsto (fun j => T.primeStatistic (φ j)) atTop (𝓝 T.zeroStatistic) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨m,R,hp,hz⟩ := P.approximate T (ε/3) he
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp (h m)) (ε/3) he
  refine ⟨max J K, fun j hj => ?_⟩
  have h1 := hp (φ j) (hK j ((le_max_right _ _).trans hj))
  have h2 := hJ j ((le_max_left _ _).trans hj)
  have ht1 := dist_triangle (T.primeStatistic (φ j))
    ((P.task m).primeStatistic (φ j)) T.zeroStatistic
  have ht2 := dist_triangle ((P.task m).primeStatistic (φ j))
    ((P.task m).zeroStatistic) T.zeroStatistic
  linarith only [ht1,ht2,h1,h2,hz]

theorem COUNTABLE_SHARP_ALONG_TO_COMMON_SHARP
    (P : ApproximateSharpPresentation)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : ∀ m : ℕ, Tendsto (fun j => (P.task m).primeStatistic (φ j))
      atTop (𝓝 (P.task m).zeroStatistic)) :
    CommonSharpAlong φ := by
  intro q _ χ hp f
  let T : PrimitiveSharpTask := ⟨q, NeZero.ne q, χ, hp, f⟩
  have ht := ALL_TASKS_OF_COUNTABLE_SHARP_ALONG P φ hφ h T
  simpa only [T, PrimitiveSharpTask.primeStatistic,
    PrimitiveSharpTask.zeroStatistic, sharpPrimeStatistic, sharpZeroStatistic] using ht

theorem COFINAL_GRAM_TO_COMMON_SHARP_ALONG
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : ArbitrarilyLateSmall (packedGramEnergy (globalRepairedTower U AX P) cut)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CommonSharpAlong φ := by
  obtain ⟨φ,hφ,hp⟩ := (COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE _ cut hc).mp h
  refine ⟨φ,hφ, COUNTABLE_SHARP_ALONG_TO_COMMON_SHARP P φ hφ ?_⟩
  intro m
  have hh := hp (4*m+1)
  simpa only [packed_onepoint_value U AX P, packed_onepoint_target U AX P] using hh

/-- The actual local duality operator evaluated along the same sequence.
The proof is Banach-Steinhaus, not an assumed local L1 bound. -/
theorem SHARP_ALONG_TO_LOCAL_L1_ALONG
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (φ : ℕ → ℕ)
    (h : ∀ f : TestFunction, Tendsto (fun j => primeStatistic χ (φ j) f)
      atTop (𝓝 (zeroStatistic χ f))) : LocalL1Along χ φ := by
  intro T hT
  let D := actualLocalDualityProvider χ T
  let g : ℕ → BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ :=
    fun j => D.functional (φ j)
  have hb : ∀ x : BoundedContinuousFunction ℝ ℝ, ∃ C : ℝ,
      ∀ j : ℕ, ‖g j x‖ ≤ C := by
    intro x
    have ht : Tendsto (fun j => g j x) atTop
        (𝓝 (zeroStatistic χ (D.test x))) := by
      simpa only [g, D.evaluate] using h (D.test x)
    obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨C, fun j => hC _ ⟨j,rfl⟩⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := g) hb
  refine ⟨Real.pi * max C 0,
    mul_nonneg Real.pi_pos.le (le_max_right C 0), ?_⟩
  intro j
  exact (D.norm_control (φ j)).trans
    (mul_le_mul_of_nonneg_left ((hC j).trans (le_max_left C 0)) Real.pi_pos.le)

theorem COMMON_SHARP_TO_ALL_LOCAL_L1_ALONG (φ : ℕ → ℕ)
    (h : CommonSharpAlong φ) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → LocalL1Along χ φ := by
  intro q _ χ hp
  exact SHARP_ALONG_TO_LOCAL_L1_ALONG χ φ (h q χ hp)

theorem COFINAL_GRAM_TO_COMMON_SHARP_AND_LOCAL_L1
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : ArbitrarilyLateSmall (packedGramEnergy (globalRepairedTower U AX P) cut)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CommonSharpAlong φ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → LocalL1Along χ φ := by
  obtain ⟨φ,hφ,hs⟩ := COFINAL_GRAM_TO_COMMON_SHARP_ALONG U AX P cut hc h
  exact ⟨φ,hφ,hs,COMMON_SHARP_TO_ALL_LOCAL_L1_ALONG φ hs⟩

theorem CESARO_GRAM_TO_COMMON_SHARP_AND_LOCAL_L1
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CommonSharpAlong φ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → LocalL1Along χ φ := by
  have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS _
    (IndependentMovingGramRoot.movingGramEnergy_nonneg cut
      (packedMoment (globalRepairedTower U AX P))
      (packedTarget (globalRepairedTower U AX P))) h
  exact COFINAL_GRAM_TO_COMMON_SHARP_AND_LOCAL_L1 U AX P cut hc
    (RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL _ hb)

/-! Literal moving-width increment identity. The previous O(1/X) receiving
condition cannot be inferred merely from a fixed-width prime increment. -/

open AHVRPNTFixedTailArithmeticIdentity AHVRPNTFixedTailBanachAbel

def horizontalDrift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (t : ℝ) : ℝ :=
  fixedResponse χ N (width (N+1)) t - fixedResponse χ N (width N) t

theorem MOVING_RESPONSE_INCREMENT_SPLIT
    {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (t : ℝ) :
    approxResponse χ (N+1) t - approxResponse χ N t =
      (fixedResponse χ (N+1) (width (N+1)) t -
        fixedResponse χ N (width (N+1)) t) + horizontalDrift χ N t := by
  rw [moving_response_eq_fixed, moving_response_eq_fixed]
  unfold horizontalDrift
  ring

theorem MOVING_RESPONSE_INCREMENT_ARITHMETIC_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    approxResponse χ (N+1) t - approxResponse χ N t =
      -powerWeight (width (N+1)) N *
        (boundarySum χ (N+1) t - boundarySum χ N t) +
      (if q = 1 then (principalCellError (width (N+1)) t N).re else 0) +
      horizontalDrift χ N t := by
  rw [MOVING_RESPONSE_INCREMENT_SPLIT,
    FIXED_RESPONSE_INCREMENT_IDENTITY χ (width (N+1)) t N hN]

#print axioms ALL_TASKS_OF_COUNTABLE_SHARP_ALONG
#print axioms SHARP_ALONG_TO_LOCAL_L1_ALONG
#print axioms COFINAL_GRAM_TO_COMMON_SHARP_AND_LOCAL_L1
#print axioms MOVING_RESPONSE_INCREMENT_ARITHMETIC_IDENTITY

end MasterPackage.IndependentCofinalSharpDuality
