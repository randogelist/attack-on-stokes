import FDSP2_ANALYTIC_FOUNDATION.AnalyticZeroSets

open Set

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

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

/-- Exclude zeros of all analytic tests which are not identically zero on U.
This avoids selecting independent observation families before specialization. -/
theorem countable_nonzero_test_exclusion {ι : Type*} [Countable ι]
    {U : Set ℂ} (hU : IsConnected U) (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ U ∧
      ∀ z ∈ U, z ∉ E → ∀ i, (∃ x ∈ U, g i x ≠ 0) → g i z ≠ 0 := by
  let T := {i : ι // ∃ x ∈ U, g i x ≠ 0}
  obtain ⟨E, hc, hsub, havoid⟩ :=
    countable_analytic_exclusion hU (fun i : T => g i.val)
      (fun i => hg i.val) (fun i => i.property)
  refine ⟨E, hc, hsub, ?_⟩
  intro z hz he i hi
  exact havoid z hz he ⟨i, hi⟩

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
