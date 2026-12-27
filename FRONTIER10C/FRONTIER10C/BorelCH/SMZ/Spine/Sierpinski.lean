import FRONTIER10C.BorelCH.SMZ.Spine.Diagonal
import FRONTIER10C.BorelCH.SMZ.Spine.Intervals

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

/-- Under CH an uncountable set of reals already has the size of the continuum. -/
theorem full_cardinality (h : CH) {S : Set ℝ} (hu : ¬ S.Countable) :
    Cardinal.mk S = Cardinal.mk ℝ := by
  refine le_antisymm (Cardinal.mk_set_le S) ?_
  have hCH : Cardinal.mk ℝ = Cardinal.aleph 1 := h
  rw [hCH, Cardinal.aleph_one_le_iff]
  exact lt_of_not_ge (fun hc => hu (Cardinal.le_aleph0_iff_set_countable.mp hc))

/-- The witness is chosen once, before the universally quantified interval lengths. -/
theorem counterexample_of_ch (h : CH) :
    ∃ S : Set ℝ, StrongMeasureZero S ∧ ¬ S.Countable ∧
      Cardinal.mk S = Cardinal.mk ℝ := by
  classical
  choose U ho hd hcover using interval_budget
  obtain ⟨S, hu, he⟩ := diagonal_selection h U ho hd
  refine ⟨S, ?_, hu, full_cardinality h hu⟩
  intro ε hε
  exact hcover ε hε S (he ε)

/-- T04. The strong measure zero witness contradicts the frozen countability claim. -/
theorem sierpinski : T04_Sierpinski := by
  intro h hBC
  obtain ⟨S, hS, hu, _⟩ := counterexample_of_ch h
  exact hu (hBC S hS)

theorem counterexample_of_isometry (h : BorelIsometry) :
    ∃ S : Set ℝ, StrongMeasureZero S ∧ ¬ S.Countable ∧
      Cardinal.mk S = Cardinal.mk ℝ :=
  counterexample_of_ch (ch_iff_borelIsometry.mpr h)

end FRONTIER10C.BorelCH.SMZ
