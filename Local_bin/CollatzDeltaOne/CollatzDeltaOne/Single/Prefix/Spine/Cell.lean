import CollatzDeltaOne.Single.Prefix.Spine.Basic
import CollatzDeltaOne.Single.Prefix.Spine.Paths.Tail
import CollatzDeltaOne.Single.Spine.Pivot

/-! Go directly from a persistent restricted class to the ordinary
density. This proof uses neither the debit bound nor numerical steering. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter
set_option autoImplicit false

theorem persistent : ClassBound (1/14) := by
  obtain ⟨d,a,_,h⟩ := Spine.Paths.common_cell
  refine ⟨d,a,d,?_⟩
  intro y hy hr t ht
  rw [node_eq]
  exact (h y hy hr t ht).trans (Spine.Paths.K_le t y)

theorem positive_of_persistent (h : ClassBound (1/14)) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨d,a,N,hN⟩ := h
  apply positive_of_class d a
  intro y hy hr
  refine frequently_atTop.2 ?_
  intro n
  exact ⟨max n N,le_max_left _ _,
    (show (1:ℝ)/1000 ≤ 1/14 by norm_num).trans (hN y hy hr _ (le_max_right n N))⟩

theorem positive_prefix : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  positive_of_persistent persistent

end CollatzDeltaOne.Single.Prefix
