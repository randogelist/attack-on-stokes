import PARTIAL_SCHANUEL.AnalyticZeroSets

open Set

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- Simultaneous exclusion for any countable family of nonzero analytic tests. -/
theorem countable_analytic_exclusion {ι : Type*} [Countable ι]
    {U : Set ℂ} (hU : IsConnected U) (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hn : ∀ i, ∃ x ∈ U, g i x ≠ 0) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ U ∧
      ∀ z ∈ U, z ∉ E → ∀ i, g i z ≠ 0 := by
  let Z : ι → Set ℂ := fun i => {z | g i z = 0} ∩ U
  have hc : ∀ i, (Z i).Countable := by
    intro i
    obtain ⟨x, hx, hnx⟩ := hn i
    exact analytic_zeroSet_countable (hg i) hU hx hnx
  refine ⟨⋃ i, Z i, Set.countable_iUnion hc, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact (show z ∈ {w | g i w = 0} ∩ U from hi).2
  · intro z hz he i hzero
    have hzi : z ∈ Z i := ⟨hzero, hz⟩
    exact he (Set.mem_iUnion.mpr ⟨i, hzi⟩)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
