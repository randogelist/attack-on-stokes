import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.NATIVE_PACKAGE.FieldCore
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Countable

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators


/-- No regular-cardinal assumption is needed. -/
theorem cs02_mk_range_eq_of_countable_fibers {α β : Type}
    (f : α → β) (hf : ∀ z : β, ({x : α | f x = z} : Set α).Countable)
    (hα : Cardinal.aleph0 < Cardinal.mk α) :
    Cardinal.mk (Set.range f) = Cardinal.mk α := by
  classical
  let g : α → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hg (z : Set.range f) : Cardinal.mk (g ⁻¹' ({z} : Set (Set.range f))) ≤
      Cardinal.aleph0 := by
    apply Cardinal.le_aleph0_iff_set_countable.mpr
    apply (hf z.val).mono
    intro x hx
    exact congrArg Subtype.val (show g x = z from hx)
  have hbound := Cardinal.mk_le_mk_mul_of_mk_preimage_le g hg
  have hle : Cardinal.mk α ≤ max (Cardinal.mk (Set.range f)) Cardinal.aleph0 :=
    hbound.trans (Cardinal.mul_le_max_of_aleph0_le_right le_rfl)
  apply le_antisymm Cardinal.mk_range_le
  rcases le_total (Cardinal.mk (Set.range f)) Cardinal.aleph0 with h | h
  · exact (hα.not_le (hle.trans (max_le h le_rfl))).elim
  · simpa only [max_eq_left h] using hle

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
