import MasterPackage.LiteralChallengerEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.CofinalLiteralEdges

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open GPTraceMomentRib ZeroLineSectorGPRib AffineCorrelationSectorGPRib
open GoldbachSectorGPRib ChallengerDefinitions ArithmeticSpecialisations
open AffineTailTwinReductionV30 AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32 AffineSingularSeriesPositivityV33
open NativeCayleyMinimalAX

/-!
SOURCE ONLY — UNCOMPILED.
Qualitative challengers do not require all the full-sequence correlation
limits. A single common cofinal subsequence suffices for zero loss, actual
affine prime-pattern tails, and Goldbach prefix validity. Full Hardy–
Littlewood and full sharp AHVRPNT are not conclusions of this weaker root.
-/

/-- Prime-only mass still has the same limit on any cofinal cutoff sequence. -/
theorem primePatternMass_subsequence_limit
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) {σ : ℝ}
    (hCorr : Tendsto (fun j : ℕ =>
      S.weightedCorrelation (φ j) / (φ j : ℝ)) atTop (𝓝 σ)) :
    Tendsto (fun j : ℕ =>
      affinePrimePatternMass S 1 (φ j) / (φ j : ℝ)) atTop (𝓝 σ) := by
  have hCont : Tendsto (fun j : ℕ =>
      affinePrimePowerContamination S 1 (φ j) / (φ j : ℝ))
      atTop (𝓝 (0 : ℝ)) :=
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes).comp hφ
  have heq :
      (fun j : ℕ => S.weightedCorrelation (φ j) / (φ j : ℝ) -
        affinePrimePowerContamination S 1 (φ j) / (φ j : ℝ)) =
      (fun j : ℕ => affinePrimePatternMass S 1 (φ j) / (φ j : ℝ)) := by
    funext j
    rw [← sub_div]
    change (affineTailWeightedMass S 1 (φ j) -
      affinePrimePowerContamination S 1 (φ j)) / (φ j : ℝ) = _
    rw [affineTailWeightedMass_decomposition]
    ring
  rw [← heq]
  simpa only [sub_zero] using hCorr.sub hCont

/-- A positive subsequential correlation limit suffices for infinitely many
actual simultaneous-prime patterns. No full correlation limit is needed. -/
theorem POSITIVE_SUBSEQUENCE_CORRELATION_TO_COFINAL_PATTERN
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun j : ℕ =>
      S.weightedCorrelation (φ j) / (φ j : ℝ)) atTop (𝓝 σ)) :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n := by
  classical
  intro R
  by_contra hNo
  push_neg at hNo
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (primePatternMass_subsequence_limit S hSlopes φ hφ hCorr))
    (σ / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (2 * affinePrimePatternMass S 1 R / σ)
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((tendsto_atTop.1 hφ) (max R (M + 1)))
  let j := max K J
  let X := φ j
  have hX : max R (M + 1) ≤ X := hJ j (le_max_right _ _)
  have hRX : R ≤ X := (le_max_left _ _).trans hX
  have hMX : M + 1 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hprefix : affinePrimePatternMass S 1 X =
      affinePrimePatternMass S 1 R := by
    unfold affinePrimePatternMass
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hRX)
    intro n hn hnot
    have hRn : R ≤ n := by
      simp only [Finset.mem_Icc] at hn hnot
      omega
    simp [hNo n hRn]
  have hd := hK j (le_max_left _ _)
  change dist (affinePrimePatternMass S 1 X / (X : ℝ)) σ < σ / 2 at hd
  rw [hprefix, Real.dist_eq] at hd
  have hlower : σ / 2 < affinePrimePatternMass S 1 R / (X : ℝ) := by
    have hh := (abs_lt.mp hd).1
    linarith
  have hl := (lt_div_iff₀ hx).mp hlower
  have hm : 2 * affinePrimePatternMass S 1 R / σ < (X : ℝ) :=
    hM.trans_le (by exact_mod_cast (show M ≤ X by omega))
  have hu := (div_lt_iff₀ hσ).mp hm
  nlinarith only [hl, hu]

/-- Monotone prefix failure cannot disappear along a cofinal subsequence. -/
theorem GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j : ℕ => goldbachPrefixIndicator (φ j))
      atTop (𝓝 (1 : ℝ))) :
    GoldbachAllRangeWeightedPositiveSector := by
  intro N h4 heven
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) N)
  let j := max K J
  have hNj : N ≤ φ j := hJ j (le_max_right _ _)
  have hd := hK j (le_max_left _ _)
  have hv : GoldbachValidUpTo (φ j) := by
    by_contra hnot
    have hz : goldbachPrefixIndicator (φ j) = 0 := by
      simp [goldbachPrefixIndicator, hnot]
    rw [hz] at hd
    norm_num [Real.dist_eq] at hd
  exact hv N hNj h4 heven

def CofinalTraceAt (G : GPTraceMomentData) (sector : MasterSector)
    (φ : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, Tendsto (fun j : ℕ => G.traceMoment sector (φ j) m)
    atTop (𝓝 (G.targetTraceMoment sector m))

/-- A common subsequence of the three literal traces, weaker than simultaneous
full GP convergence. -/
def COFINAL_THREE_LITERAL_TRACE_ROOT (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ZeroLineTaskPresentation U) : Prop :=
  ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    CofinalTraceAt (zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P) .zeroLine φ ∧
    CofinalTraceAt affineCorrelationTraceData .affineCorrelation φ ∧
    CofinalTraceAt goldbachPrefixTraceData .goldbachReflection φ

theorem FULL_LITERAL_ROOT_TO_COFINAL_ROOT (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ZeroLineTaskPresentation U)
    (h : LiteralChallengerEdges.THREE_LITERAL_TRACE_ROOT U AX P) :
    COFINAL_THREE_LITERAL_TRACE_ROOT U AX P := by
  refine ⟨id, tendsto_id, ?_⟩
  exact h

/-- The weakened root already reaches four literal challengers. -/
theorem COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (hSing : AffineSingularSeriesSector)
    (h : COFINAL_THREE_LITERAL_TRACE_ROOT U AX P) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  obtain ⟨φ, hφ, hZero, hAffine, hGold⟩ := h
  have hZeroFull : GPTraceMomentAt
      (zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P) .zeroLine := by
    intro m
    simpa only [zeroLineTraceData] using hZero m
  have hRH : CHALLENGER_UNIVERSAL_RH U :=
    SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH AX.AX_CAYLEY_STRUCTURAL U
      (ZERO_LINE_TRACE_TO_SECTOR AX.AX_CAYLEY_STRUCTURAL U P hZeroFull)
  have hD : CHALLENGER_DICKSON := by
    intro S hEligible
    have hCorr : Tendsto (fun j : ℕ =>
        S.weightedCorrelation (φ j) / (φ j : ℝ))
        atTop (𝓝 S.singularSeries) := by
      have ht := hAffine (affineCorrelationTaskCode S)
      simpa [affineCorrelationTraceData, affineCorrelationTraceValue,
        affineCorrelationTraceTarget, hEligible] using ht
    have hPos : 0 < S.singularSeries :=
      ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE S hEligible.2.2
        (hSing S hEligible)
    exact POSITIVE_SUBSEQUENCE_CORRELATION_TO_COFINAL_PATTERN
      S hEligible.2.1 φ hφ hPos hCorr
  have hTPC : CHALLENGER_TWIN_PRIME := by
    intro R
    obtain ⟨n, hn, hp⟩ := hD (pairPattern 2).toAffineSystem twinPair_eligible R
    exact ⟨n, hn, twinAt_of_pairPattern_primePattern hp⟩
  have hGoldLim : Tendsto (fun j : ℕ => goldbachPrefixIndicator (φ j))
      atTop (𝓝 (1 : ℝ)) := by
    simpa [goldbachPrefixTraceData] using hGold 0
  have hGB : CHALLENGER_STRONG_GOLDBACH :=
    GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      (GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE φ hφ hGoldLim)
  exact ⟨hRH, hD, hTPC, hGB⟩

theorem NATIVE_CAYLEY_COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ZeroLineTaskPresentation U)
    (hSing : AffineSingularSeriesSector)
    (h : COFINAL_THREE_LITERAL_TRACE_ROOT U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH :=
  COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P hSing h

#print axioms primePatternMass_subsequence_limit
#print axioms POSITIVE_SUBSEQUENCE_CORRELATION_TO_COFINAL_PATTERN
#print axioms GOLDBACH_COFINAL_PREFIX_TO_ALL_RANGE
#print axioms COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS
#print axioms NATIVE_CAYLEY_COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS

end MasterPackage.CofinalLiteralEdges
