import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_UNCOUNTABLE_CARDINALITY_DETECTION.supplication_01.FieldCardinality
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_03.IndexCardinalityProvider_uncompiled
import Mathlib.RingTheory.Algebraic.Basic

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


theorem cs05_trdeg_generatedBy_of_independent (K : Type u) [Field K]
    [Algebra K ℂ] [Countable K] {ι : Type} (f : ι → ℂ)
    (hf : AlgebraicIndependent K f) (hi : Cardinal.aleph0 ≤ Cardinal.mk ι) :
    Algebra.trdeg K (↥(rcGeneratedBy K f)) = Cardinal.mk ι := by
  let L := rcGeneratedBy K f
  let g : ι → L := fun i =>
    ⟨f i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hg : AlgebraicIndependent K g := by
    apply AlgebraicIndependent.of_comp L.val
    exact hf
  have hL : Cardinal.mk L ≤ Cardinal.mk ι :=
    (cs02_adjoin_card_le K ℂ _).trans
      (sup_le hi Cardinal.mk_range_le)
  apply le_antisymm ?_ hg.cardinalMk_le_trdeg
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K (↥L)
  rw [← hB.cardinalMk_eq_trdeg]
  exact (Cardinal.mk_subtype_le _).trans hL

theorem cs05_index_product_card (T : Set ℝ) (hT : T.Nonempty) :
    Cardinal.mk (T × DirichletLIndex) =
      max Cardinal.aleph0 (Cardinal.mk T) := by
  obtain ⟨x, hx⟩ := hT
  have hT0 : Cardinal.mk T ≠ 0 := by
    intro h
    letI : IsEmpty T := Cardinal.mk_eq_zero_iff.mp h
    exact isEmptyElim (⟨x, hx⟩ : T)
  have hI : Cardinal.mk DirichletLIndex = Cardinal.aleph0 :=
    kx06_index_cardinality_candidate
  simp only [Cardinal.mk_prod, Cardinal.lift_id, hI]
  rw [Cardinal.mul_eq_max_of_aleph0_le_right hT0 le_rfl, max_comm]

theorem cs05_degree_nonempty (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (F : ℝ → DirichletLIndex → ℂ) (P T : Set ℝ) (hTP : T ⊆ P)
    (hAI : AlgebraicIndependent K (rcFamily F P)) (hT : T.Nonempty) :
    rcDegree K F T = max Cardinal.aleph0 (Cardinal.mk T) := by
  let e : T × DirichletLIndex → P × DirichletLIndex :=
    fun a => (⟨a.1.val, hTP a.1.property⟩, a.2)
  have he : Function.Injective e := by
    intro a b hab
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : P × DirichletLIndex => z.1.val) hab
    · exact congrArg (fun z : P × DirichletLIndex => z.2) hab
  have hsub : AlgebraicIndependent K (rcFamily F T) := hAI.comp e he
  have hprod := cs05_index_product_card T hT
  have hi : Cardinal.aleph0 ≤ Cardinal.mk (T × DirichletLIndex) := by
    rw [hprod]
    exact le_max_left _ _
  exact (cs05_trdeg_generatedBy_of_independent K (rcFamily F T) hsub hi).trans hprod

theorem cs05_degree_empty (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) :
    rcDegree K F ∅ = 0 := by
  letI : IsEmpty ((∅ : Set ℝ) × DirichletLIndex) := inferInstance
  unfold rcDegree rcGeneratedBy
  rw [Set.range_eq_empty (rcFamily F (∅ : Set ℝ)), IntermediateField.adjoin_empty]
  let L := (⊥ : IntermediateField K ℂ)
  have hAlg : Algebra.IsAlgebraic K (↥L) := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv K ℂ).symm.surjective x
    rw [IntermediateField.botEquiv_symm]
    exact isAlgebraic_algebraMap y
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K (↥L)
  letI : IsEmpty B := hB.isEmpty_iff_isAlgebraic.mpr hAlg
  rw [← hB.cardinalMk_eq_trdeg]
  exact Cardinal.mk_eq_zero _

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
