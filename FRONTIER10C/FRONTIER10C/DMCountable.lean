import Mathlib

/-! Countability of the relative algebraic closure of a countably generated
subfield in characteristic zero. -/

set_option autoImplicit false

namespace FRONTIER10C.DTA
open Cardinal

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
    (Algebra.IsAlgebraic.cardinalMk_le_max (↥K₀)
      (↥(algebraicClosure (↥K₀) F))).trans (max_le hK le_rfl)
  have hset : (↑(algebraicClosure (↥K₀) F) : Set F).Countable :=
    le_aleph0_iff_set_countable.mp hC
  exact hset.mono fun _ hx => mem_algebraicClosure_iff.mpr hx

end FRONTIER10C.DTA
