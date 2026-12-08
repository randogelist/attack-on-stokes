import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.NATIVE_PACKAGE.FieldCore
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


/-- Cardinal bound for generated fields, with arbitrary coefficient universes. -/
theorem cs02_adjoin_card_le (K : Type u) [Field K] [Countable K]
    (L : Type) [Field L] [Algebra K L] (s : Set L) :
    Cardinal.mk (↥(IntermediateField.adjoin K s)) ≤
      Cardinal.aleph0 ⊔ Cardinal.mk s := by
  have hK : Cardinal.lift.{0} (Cardinal.mk K) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0 (α := K))
  apply (Cardinal.lift_le.{u}).mp
  calc
    Cardinal.lift.{u} (Cardinal.mk (↥(IntermediateField.adjoin K s))) ≤
        Cardinal.lift.{0} (Cardinal.mk K) ⊔
          Cardinal.lift.{u} (Cardinal.mk s) ⊔ Cardinal.aleph0 :=
      IntermediateField.lift_cardinalMk_adjoin_le K s
    _ ≤ Cardinal.aleph0 ⊔ Cardinal.lift.{u} (Cardinal.mk s) :=
      sup_le (sup_le (hK.trans le_sup_left) le_sup_right) le_sup_left
    _ = Cardinal.lift.{u} (Cardinal.aleph0 ⊔ Cardinal.mk s) := by
      rw [Cardinal.lift_max, Cardinal.lift_aleph0]

/-- Every uncountable extension of a countable field has transcendence
degree equal to its underlying cardinality. -/
theorem cs02_trdeg_eq_cardinal_of_uncountable (K : Type u) [Field K] [Countable K]
    (L : Type) [Field L] [Algebra K L] (hL : Cardinal.aleph0 < Cardinal.mk L) :
    Algebra.trdeg K L = Cardinal.mk L := by
  classical
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K L
  let M := IntermediateField.adjoin K (Set.range ((↑) : B → L))
  letI : Algebra.IsAlgebraic M L := hB.isAlgebraic_field
  have hM : Cardinal.mk M ≤ Cardinal.aleph0 ⊔ Cardinal.mk B :=
    (cs02_adjoin_card_le K L _).trans
      (sup_le le_sup_left (Cardinal.mk_range_le.trans le_sup_right))
  have hcard : Cardinal.mk L ≤ Cardinal.aleph0 ⊔ Cardinal.mk B :=
    (Algebra.IsAlgebraic.cardinalMk_le_max M L).trans (max_le hM le_sup_left)
  rw [← hB.cardinalMk_eq_trdeg]
  apply le_antisymm (Cardinal.mk_subtype_le _)
  rcases le_total (Cardinal.mk B) Cardinal.aleph0 with h | h
  · exact (hL.not_le (hcard.trans (sup_le le_rfl h))).elim
  · simpa only [sup_eq_right.mpr h] using hcard

theorem cs02_trdeg_adjoin_of_uncountable (K : Type u) [Field K]
    [Algebra K ℂ] [Countable K] (s : Set ℂ)
    (hs : Cardinal.aleph0 < Cardinal.mk s) :
    Algebra.trdeg K (↥(IntermediateField.adjoin K s)) = Cardinal.mk s := by
  let L := IntermediateField.adjoin K s
  have hlo : Cardinal.mk s ≤ Cardinal.mk L :=
    Cardinal.mk_le_mk_of_subset (IntermediateField.subset_adjoin K s)
  have hhi : Cardinal.mk L ≤ Cardinal.mk s :=
    (cs02_adjoin_card_le K ℂ s).trans (sup_le hs.le le_rfl)
  exact (cs02_trdeg_eq_cardinal_of_uncountable K (↥L) (hs.trans_le hlo)).trans
    (le_antisymm hhi hlo)

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
