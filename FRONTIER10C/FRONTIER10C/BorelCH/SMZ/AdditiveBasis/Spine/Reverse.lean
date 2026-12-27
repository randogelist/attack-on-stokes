import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

open scoped Pointwise

set_option autoImplicit false

/-- The converse uses only a sum cover and two cardinal upper bounds. -/
theorem ch_of_sum_cover {S T : Set ℝ}
    (hS : Cardinal.mk ↥S ≤ Cardinal.aleph 1)
    (hT : Cardinal.mk ↥T ≤ Cardinal.aleph 1)
    (hsum : S + T = Set.univ) : CH := by
  have hprod : Cardinal.mk ↥(S + T) ≤ Cardinal.mk ↥S * Cardinal.mk ↥T :=
    Cardinal.mk_add_le
  have hi : Cardinal.mk ↥(S + T) ≤ Cardinal.aleph 1 :=
    hprod.trans (Cardinal.mul_le_of_le (Cardinal.aleph0_le_aleph 1) hS hT)
  rw [hsum, Cardinal.mk_univ] at hi
  change Cardinal.mk ℝ = Cardinal.aleph 1
  apply le_antisymm hi
  rw [Cardinal.mk_real]
  exact Cardinal.aleph_one_le_continuum

/-- T08. The strong measure zero property is unnecessary in this direction. -/
theorem converse : T08_AdditiveReverse := by
  intro h
  obtain ⟨S, _, hsize, hsum⟩ := h
  exact ch_of_sum_cover (S := S) (T := S) hsize.le hsize.le hsum

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
