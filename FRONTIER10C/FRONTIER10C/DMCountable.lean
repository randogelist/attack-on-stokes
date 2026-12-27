import Mathlib

/-! Countability of the relative algebraic closure of a countably generated
subfield in characteristic zero. -/

set_option autoImplicit false

namespace FRONTIER10C.DTA
open Cardinal

private theorem alg_card_bound (E L : Type) [Field E] [Field L] [Algebra E L]
    [Algebra.IsAlgebraic E L] (hE : #E ≤ ℵ₀) : #L ≤ ℵ₀ :=
  (Algebra.IsAlgebraic.cardinalMk_le_max E L).trans (max_le hE le_rfl)

/-- Once a countable set of real anchors or earlier sample values is fixed,
only countably many further elements in the ambient field are algebraic
over the field they generate. -/
theorem countable_alg_adjoin {F : Type} [Field F] [CharZero F]
    (s : Set F) (hs : s.Countable) :
    {x : F | IsAlgebraic (↥(IntermediateField.adjoin ℚ s)) x}.Countable := by
  let K₀ := IntermediateField.adjoin ℚ s
  have hK : #(↥K₀) ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le ℚ s).trans
      (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl)
  have hC : #(↥(algebraicClosure (↥K₀) F)) ≤ ℵ₀ :=
    alg_card_bound (↥K₀) (↥(algebraicClosure (↥K₀) F)) hK
  have hset : (↑(algebraicClosure (↥K₀) F) : Set F).Countable :=
    le_aleph0_iff_set_countable.mp hC
  exact hset.mono fun _ hx => mem_algebraicClosure_iff.mpr hx

end FRONTIER10C.DTA
