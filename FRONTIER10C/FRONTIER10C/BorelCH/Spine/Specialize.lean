import FRONTIER10C.BorelCH.Spine.Reverse

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

/-- A single discrete alphabet of size ℵ₂ suffices to test CH. -/
theorem ch_iff_fixed {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph 2) : CH ↔ ColorPrinciple I ℝ := by
  rw [colorPrinciple_iff hI]
  change Cardinal.mk ℝ = Cardinal.aleph 1 ↔ Cardinal.mk ℝ ≤ Cardinal.aleph 1
  have hlo : Cardinal.aleph 1 ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  exact ⟨fun h => h.le, fun h => le_antisymm h hlo⟩

theorem forward_isometry : T01_Forward := by
  intro hCH I ti di hI c hc
  exact (ch_iff_fixed hI).mp hCH c hc

theorem reverse_isometry : T02_Reverse := by
  intro h
  let I : Type := (Cardinal.aleph 2).out
  have hI : Cardinal.mk I = Cardinal.aleph 2 := Cardinal.mk_out _
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  apply (ch_iff_fixed hI).mpr
  intro c hc
  exact h I hI c hc

end FRONTIER10C.BorelCH
