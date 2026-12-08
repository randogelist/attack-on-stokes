import MasterPackage.AffineDyadicAbundance_uncompiled
import MasterPackage.AHVRTwoPointPairBridgeV35_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.PairCurvatureDyadicEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceV34
open AffineDyadicAbundance_uncompiled
open LiteralPairGramV35
open AHVRTwoPointPairBridgeV35

/-! UNCOMPILED. From the literal V35 curvature law, derive an unweighted
prime-pair abundance bound in every late dyadic block, not just TPC.
The all-affine and pair results reuse genuine V34 positivity. -/

theorem ALL_AFFINE_GP_TO_DYADIC_ABUNDANCE
    (h : GPTraceMomentRib.GPTraceMomentAt affineCorrelationTraceData
      .affineCorrelation) :
    ∀ S : FiniteAffineSystem, S.Eligible →
      ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
        (S.singularSeries / 2 * (X : ℝ)) /
          ((2 * Real.log (X : ℝ)) ^ S.forms.card) ≤
          (affineTailPrimePatternCount S (X + 1) (2 * X) : ℝ) := by
  intro S hS
  exact AFFINE_CORRELATION_TO_DYADIC_ABUNDANCE S hS.2.1
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
    (AFFINE_CORRELATION_TRACE_TO_SECTOR h S hS)

theorem PAIR_LAW_TO_DYADIC_ABUNDANCE
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (h : LiteralPairLaw d) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (pairSingularConstant d / 2 * (X : ℝ)) /
        ((2 * Real.log (X : ℝ)) ^ (2 : ℕ)) ≤
        (affineTailPrimePatternCount (pairPattern d).toAffineSystem
          (X + 1) (2 * X) : ℝ) := by
  let S := (pairPattern d).toAffineSystem
  have hS : S.Eligible := pair_eligible_even d he
  have hPos : 0 < S.singularSeries :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
  have hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 S.singularSeries) := by
    change Tendsto (fun X : ℕ => (pairPattern d).weightedCorrelation X / (X : ℝ))
      atTop (𝓝 (pairSingularConstant d))
    simpa only [pair_weightedCorrelation_eq d _ hd] using h
  have hcard : S.forms.card = 2 := by
    change (pairPattern d).toAffineSystem.forms.card = 2
    rw [pair_forms]
    have hn : (⟨1, 0⟩ : AffineForm) ≠ ⟨1, d⟩ := by
      intro hEq
      have heq := congrArg AffineForm.intercept hEq
      omega
    simp [hn]
  have hAb := AFFINE_CORRELATION_TO_DYADIC_ABUNDANCE S hS.2.1 hPos hCorr
  rw [hcard] at hAb
  exact hAb

theorem CURVATURE_TO_DYADIC_PRIME_PAIRS
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d)
    (h : LiteralCurvatureLaw d) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∃ n : ℕ, X < n ∧ n ≤ 2 * X ∧ n.Prime ∧ (n + d).Prime := by
  have hPair := (LITERAL_CURVATURE_IFF_PAIR_LAW d hd).mp h
  let S := (pairPattern d).toAffineSystem
  have hS : S.Eligible := pair_eligible_even d he
  have hPos := (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
  have hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 S.singularSeries) := by
    change Tendsto (fun X : ℕ => (pairPattern d).weightedCorrelation X / (X : ℝ))
      atTop (𝓝 (pairSingularConstant d))
    simpa only [pair_weightedCorrelation_eq d _ hd] using hPair
  obtain ⟨K, hK⟩ := AFFINE_CORRELATION_TO_EVENTUAL_DYADIC_HIT S hS.2.1 hPos hCorr
  refine ⟨K, ?_⟩
  intro X hX
  obtain ⟨n, hn, hn2, hp⟩ := hK X hX
  exact ⟨n, hn, hn2, (pair_primePattern_iff d n).mp hp⟩

theorem TWIN_CURVATURE_TO_EVERY_LATE_DYADIC_WINDOW
    (h : LiteralCurvatureLaw 2) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∃ n : ℕ, X < n ∧ n ≤ 2 * X ∧ n.Prime ∧ (n + 2).Prime :=
  CURVATURE_TO_DYADIC_PRIME_PAIRS 2 (by decide) (by decide) h

theorem TWIN_CURVATURE_TO_DYADIC_ABUNDANCE
    (h : LiteralCurvatureLaw 2) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (pairSingularConstant 2 / 2 * (X : ℝ)) /
        ((2 * Real.log (X : ℝ)) ^ (2 : ℕ)) ≤
        (affineTailPrimePatternCount (pairPattern 2).toAffineSystem
          (X + 1) (2 * X) : ℝ) :=
  PAIR_LAW_TO_DYADIC_ABUNDANCE 2 (by decide) (by decide)
    ((LITERAL_CURVATURE_IFF_PAIR_LAW 2 (by decide)).mp h)

#print axioms ALL_AFFINE_GP_TO_DYADIC_ABUNDANCE
#print axioms TWIN_CURVATURE_TO_EVERY_LATE_DYADIC_WINDOW
#print axioms TWIN_CURVATURE_TO_DYADIC_ABUNDANCE

end MasterPackage.PairCurvatureDyadicEdges_uncompiled
