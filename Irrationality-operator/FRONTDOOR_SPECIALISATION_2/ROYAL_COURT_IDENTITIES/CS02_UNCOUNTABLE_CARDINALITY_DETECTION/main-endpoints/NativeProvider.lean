import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS01_KX04_POLYNOMIAL_FIBERS.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_UNCOUNTABLE_CARDINALITY_DETECTION.supplication_01.FieldCardinality
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_UNCOUNTABLE_CARDINALITY_DETECTION.supplication_02.CountableFiberCardinality
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_03.IndexCardinalityProvider_uncompiled

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


/-- The full CS02 endpoint, for every uncountable real subset. -/
theorem CS02_native (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (S : Set ℝ) (hS : S ⊆ H b σ) (hunc : Cardinal.aleph0 < Cardinal.mk S)
    (i : DirichletLIndex) :
    Cardinal.mk (Set.range (rcCoordinate (rcReadout b σ hb hs ht) S i)) =
      Cardinal.mk S ∧
    Algebra.trdeg K (↥(rcGeneratedBy K
      (rcCoordinate (rcReadout b σ hb hs ht) S i))) = Cardinal.mk S ∧
    rcDegree K (rcReadout b σ hb hs ht) S = Cardinal.mk S := by
  classical
  let F := rcReadout b σ hb hs ht
  let f := rcCoordinate F S i
  let g := rcFamily F S
  have hf (z : ℂ) : ({x : S | f x = z} : Set S).Countable := by
    apply ((cs01_real_coordinate_fiber b σ hb hs ht i z).preimage
      (f := ((↑) : S → ℝ)) Subtype.val_injective).mono
    intro x hx
    exact ⟨hS x.property, hx⟩
  have hcard : Cardinal.mk (Set.range f) = Cardinal.mk S :=
    cs02_mk_range_eq_of_countable_fibers f hf hunc
  have hsub : Set.range f ⊆ Set.range g := by
    rintro z ⟨x, rfl⟩
    exact ⟨(x, i), rfl⟩
  have hindex : Cardinal.mk DirichletLIndex = Cardinal.aleph0 :=
    kx06_index_cardinality_candidate
  have hprod : Cardinal.mk (S × DirichletLIndex) = Cardinal.mk S := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hindex]
    exact Cardinal.mul_eq_left hunc.le hunc.le (ne_of_gt Cardinal.aleph0_pos)
  have hfull : Cardinal.mk (Set.range g) = Cardinal.mk S := by
    apply le_antisymm (Cardinal.mk_range_le.trans_eq hprod)
    exact hcard.ge.trans (Cardinal.mk_le_mk_of_subset hsub)
  refine ⟨hcard, ?_, ?_⟩
  · exact (cs02_trdeg_adjoin_of_uncountable K (Set.range f)
      (by rw [hcard]; exact hunc)).trans hcard
  · exact (cs02_trdeg_adjoin_of_uncountable K (Set.range g)
      (by rw [hfull]; exact hunc)).trans hfull

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
