import MasterPackage.IndependentGramMasterObstructions_uncompiled
import MasterPackage.CofinalPositiveCorrelation_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled
import MasterPackage.FinitePoissonMasterWindowEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentCofinalGramEdges

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentMovingGramRoot IndependentNormalizedMasterClosure
open IndependentGlobalZeroDefectEdges IndependentDenseOnePointEdges
open IndependentGramMasterObstructions
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32 AffineSingularSeriesPositivityV33
open AffineSingularSeriesConvergenceV34 CofinalPositiveCorrelation
open FinitePoissonMasterWindowEdges NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED.
Arbitrarily small Gram energies at arbitrarily late cutoffs give one
common cofinal sequence on which EVERY packed coordinate converges.
The literal qualitative challengers follow; full-sequence HL and
AHVRPNT require additional convergence information.
-/

def ArbitrarilyLateSmall (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ f r < ε

theorem COFINAL_ZERO_OF_ARBITRARILY_LATE_SMALL
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : ArbitrarilyLateSmall f) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun j => f (φ j)) atTop (𝓝 0) := by
  classical
  have hex (j : ℕ) : ∃ r : ℕ, j ≤ r ∧ f r < 1 / ((j : ℝ)+1) :=
    h _ (by positivity) j
  choose φ hφ hsmall using hex
  refine ⟨φ, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop R] with j hj
    exact hj.trans (hφ j)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1/ε)
    refine ⟨J, fun j hj => ?_⟩
    have hjr : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden : 0 < (j : ℝ)+1 := by positivity
    have hlt : 1/ε < (j : ℝ)+1 := by linarith
    have hrec : 1/((j : ℝ)+1) < ε := by
      apply (div_lt_iff₀ hden).2
      have hh := (div_lt_iff₀ hε).mp hlt
      simpa only [mul_comm] using hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf (φ j))]
    exact (hsmall j).trans hrec

theorem ARBITRARILY_LATE_SMALL_OF_COFINAL_ZERO
    (f : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j => f (φ j)) atTop (𝓝 0)) :
    ArbitrarilyLateSmall f := by
  intro ε hε R
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp h) ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  let j := max J K
  refine ⟨φ j, hK j (le_max_right _ _), ?_⟩
  have hh := hJ j (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

/-- This equivalence has one common cutoff sequence, not a separate
subsequence for each arithmetic system. -/
theorem COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    ArbitrarilyLateSmall (packedGramEnergy M cut) ↔
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        ∀ n : ℕ, Tendsto (fun j => packedMoment M (φ j) n)
          atTop (𝓝 (packedTarget M n)) := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hE⟩ := COFINAL_ZERO_OF_ARBITRARILY_LATE_SMALL
      (packedGramEnergy M cut)
      (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
    refine ⟨φ, hφ, ?_⟩
    exact MOVING_GRAM_ZERO_TO_COORDINATES (cut ∘ φ) (hc.comp hφ)
      (fun j => packedMoment M (φ j)) (packedTarget M) hE
  · rintro ⟨φ, hφ, hp⟩
    apply ARBITRARILY_LATE_SMALL_OF_COFINAL_ZERO (packedGramEnergy M cut) φ hφ
    exact COORDINATES_TO_MOVING_GRAM_ZERO (cut ∘ φ)
      (fun j => packedMoment M (φ j)) (packedTarget M) hp

theorem COFINAL_GRAM_TO_ALL_AFFINE_POSITIVE_CORRELATION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (h : ArbitrarilyLateSmall (packedGramEnergy (globalRepairedTower U AX P) cut)) :
    AllAffineCofinalPositive := by
  obtain ⟨φ, hφ, hcoord⟩ :=
    (COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE _ cut hc).mp h
  intro S hS
  have hp := hcoord (packedAffineIndex S)
  simp only [packedAffineValue U AX P S hS, packedAffineTarget U AX P S hS] at hp
  exact cofinalPositive_of_positive_limit_along S φ hφ
    (ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE S hS.2.2 (hs S hS)) hp

theorem COFINAL_GRAM_TO_FOUR_LITERAL_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (h : ArbitrarilyLateSmall (packedGramEnergy (globalRepairedTower U AX P) cut)) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  have hRG := COFINAL_GRAM_SMALLNESS_TO_RH_AND_GOLDBACH U AX P cut hc h
  have ha := COFINAL_GRAM_TO_ALL_AFFINE_POSITIVE_CORRELATION U AX P cut hc hs h
  exact ⟨hRG.1, COFINAL_POSITIVE_CORRELATION_TO_DICKSON ha,
    COFINAL_POSITIVE_CORRELATION_TO_TPC (ha (pairPattern 2).toAffineSystem
      AffineTailTwinReductionV30.twinPair_eligible), hRG.2⟩

theorem NATIVE_CAYLEY_COFINAL_GRAM_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : ArbitrarilyLateSmall
      (packedGramEnergy (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut)) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH :=
  COFINAL_GRAM_TO_FOUR_LITERAL_CHALLENGERS U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P cut hc NATIVE_AFFINE_SINGULAR_SERIES_SECTOR h

#print axioms COFINAL_GRAM_IFF_COMMON_PACKED_SUBSEQUENCE
#print axioms COFINAL_GRAM_TO_ALL_AFFINE_POSITIVE_CORRELATION
#print axioms NATIVE_CAYLEY_COFINAL_GRAM_TO_FOUR_CHALLENGERS

end MasterPackage.IndependentCofinalGramEdges
