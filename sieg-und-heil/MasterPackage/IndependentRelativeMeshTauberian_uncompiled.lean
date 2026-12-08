import MasterPackage.IndependentCofinalGramEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentRelativeMeshTauberian

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentCofinalGramEdges IndependentMovingGramRoot
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerNativeBoundV32
open AffineSingularSeriesConvergenceV34 FinitePoissonMasterWindowEdges
open NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A relatively fine bracketing mesh of selected cutoffs is enough to upgrade
sampled normalized affine correlations to full Hardy--Littlewood limits.
This uses monotonicity of the literal nonnegative Mangoldt prefix sums.
No assertion is made that such a mesh of small master energies exists.
-/

/-- For every tolerance and starting index, all sufficiently late
cutoffs have selected cutoffs on BOTH sides, with relative errors <= δ. -/
def RelativeBracketingMesh (φ : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
    ∃ j k : ℕ, J ≤ j ∧ J ≤ k ∧ 0 < φ j ∧
      φ j ≤ X ∧ X ≤ φ k ∧
      (1-δ)*(X : ℝ) ≤ (φ j : ℝ) ∧
      (φ k : ℝ) ≤ (1+δ)*(X : ℝ)

theorem weightedCorrelation_monotone (S : FiniteAffineSystem) :
    Monotone S.weightedCorrelation := by
  intro X Y hXY
  unfold FiniteAffineSystem.weightedCorrelation
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl hXY)
    (fun n _ _ => mangoldtProduct_nonneg S n)

/-- Quantitative finite bracket inequality. Its lower bound remains valid
even when σ - η is negative. -/
theorem NORMALIZED_PREFIX_BRACKET
    (F : ℕ → ℝ) (hF : Monotone F) {σ δ η : ℝ}
    (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (A X B : ℕ) (hA0 : 0 < A) (hAX : A ≤ X) (hXB : X ≤ B)
    (hCloseA : (1-δ)*(X : ℝ) ≤ (A : ℝ))
    (hCloseB : (B : ℝ) ≤ (1+δ)*(X : ℝ))
    (hErrA : |F A / (A : ℝ) - σ| ≤ η)
    (hErrB : |F B / (B : ℝ) - σ| ≤ η) :
    σ - σ*δ - η ≤ F X / (X : ℝ) ∧
      F X / (X : ℝ) ≤ σ + σ*δ + η + η*δ := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA0
  have hx : 0 < (X : ℝ) := by exact_mod_cast (hA0.trans_le hAX)
  have hb : 0 < (B : ℝ) := by exact_mod_cast ((hA0.trans_le hAX).trans_le hXB)
  have hax : (A : ℝ) ≤ (X : ℝ) := by exact_mod_cast hAX
  have hAlo : (σ-η)*(A : ℝ) ≤ F A := by
    apply (le_div_iff₀ ha).mp
    linarith [(abs_le.mp hErrA).1]
  have hBhi : F B ≤ (σ+η)*(B : ℝ) := by
    apply (div_le_iff₀ hb).mp
    linarith [(abs_le.mp hErrB).2]
  constructor
  · apply (le_div_iff₀ hx).mpr
    calc
      _ = σ*((1-δ)*(X : ℝ)) - η*(X : ℝ) := by ring
      _ ≤ σ*(A : ℝ) - η*(A : ℝ) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hCloseA hσ)
          (mul_le_mul_of_nonneg_left hax hη)
      _ = (σ-η)*(A : ℝ) := by ring
      _ ≤ F A := hAlo
      _ ≤ F X := hF hAX
  · apply (div_le_iff₀ hx).mpr
    calc
      F X ≤ F B := hF hXB
      _ ≤ (σ+η)*(B : ℝ) := hBhi
      _ ≤ (σ+η)*((1+δ)*(X : ℝ)) :=
        mul_le_mul_of_nonneg_left hCloseB (add_nonneg hσ hη)
      _ = _ := by ring

/-- Genuine Tauberian upgrade: sparse cofinal samples alone are not enough,
but asymptotically arbitrarily fine relative bracketing and monotonicity are. -/
theorem MONOTONE_NORMALIZED_LIMIT_OF_RELATIVE_MESH
    (F : ℕ → ℝ) (hF : Monotone F) (φ : ℕ → ℕ)
    (hm : RelativeBracketingMesh φ) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : Tendsto (fun j => F (φ j) / (φ j : ℝ)) atTop (𝓝 σ)) :
    Tendsto (fun X => F X / (X : ℝ)) atTop (𝓝 σ) := by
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
    have hδ0 := hδ.le
    nlinarith only [hh, hδ0]
  have hηδ : η*δ ≤ η := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 hη.le
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp h) η hη
  obtain ⟨R, hR⟩ := hm δ hδ J
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨j, k, hj, hk, ha, hax, hxb, hca, hcb⟩ := hR X hX
  have hEa := (hJ j hj).le
  have hEb := (hJ k hk).le
  rw [Real.dist_eq] at hEa hEb
  have ht := NORMALIZED_PREFIX_BRACKET F hF hσ hη.le
    (φ j) X (φ k) ha hax hxb hca hcb hEa hEb
  rw [Real.dist_eq]
  apply abs_lt.mpr
  dsimp [η] at ht hηδ
  constructor <;> linarith only [ht.1, ht.2, hσδ, hηδ, hε]

theorem AFFINE_LIMIT_OF_RELATIVE_MESH
    (S : FiniteAffineSystem) (φ : ℕ → ℕ)
    (hm : RelativeBracketingMesh φ) (hσ : 0 ≤ S.singularSeries)
    (h : Tendsto (fun j => S.weightedCorrelation (φ j) / (φ j : ℝ))
      atTop (𝓝 S.singularSeries)) :
    Tendsto (fun X => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 S.singularSeries) :=
  MONOTONE_NORMALIZED_LIMIT_OF_RELATIVE_MESH S.weightedCorrelation
    (weightedCorrelation_monotone S) φ hm hσ h

/-- If the common small-energy cutoffs have a relative mesh, the full
affine law follows, not just Dickson or TPC. -/
theorem GRAM_MESH_ZERO_TO_FULL_AFFINE_CORRELATION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation)
    (cut φ : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hφ : Tendsto φ atTop atTop) (hm : RelativeBracketingMesh φ)
    (hs : AffineSingularSeriesSector)
    (h : Tendsto (fun j => packedGramEnergy (globalRepairedTower U AX P) cut (φ j))
      atTop (𝓝 0)) :
    AffineNormalizedCorrelationSector := by
  have hcoord := MOVING_GRAM_ZERO_TO_COORDINATES (cut ∘ φ) (hc.comp hφ)
    (fun j => packedMoment (globalRepairedTower U AX P) (φ j))
    (packedTarget (globalRepairedTower U AX P)) h
  intro S hS
  have hp := hcoord (packedAffineIndex S)
  simp only [packedAffineValue U AX P S hS, packedAffineTarget U AX P S hS] at hp
  exact AFFINE_LIMIT_OF_RELATIVE_MESH S φ hm
    (AffineSingularSeriesPositivityV33.ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
      S hS.2.2 (hs S hS)).le hp

theorem NATIVE_CAYLEY_GRAM_MESH_ZERO_TO_HARDY_LITTLEWOOD
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut φ : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hφ : Tendsto φ atTop atTop) (hm : RelativeBracketingMesh φ)
    (h : Tendsto (fun j =>
      packedGramEnergy (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut (φ j))
      atTop (𝓝 0)) :
    AffineSector :=
  AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
    ⟨NATIVE_AFFINE_SINGULAR_SERIES_SECTOR,
      GRAM_MESH_ZERO_TO_FULL_AFFINE_CORRELATION U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
        P cut φ hc hφ hm NATIVE_AFFINE_SINGULAR_SERIES_SECTOR h⟩

#print axioms NORMALIZED_PREFIX_BRACKET
#print axioms MONOTONE_NORMALIZED_LIMIT_OF_RELATIVE_MESH
#print axioms GRAM_MESH_ZERO_TO_FULL_AFFINE_CORRELATION
#print axioms NATIVE_CAYLEY_GRAM_MESH_ZERO_TO_HARDY_LITTLEWOOD

end MasterPackage.IndependentRelativeMeshTauberian
