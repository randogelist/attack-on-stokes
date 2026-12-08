import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS05_EXACT_TRANSCENDENCE_SPECTRUM.supplication_01.IndependentDegree
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


theorem cs05_subset_of_card (P : Set ℝ) (κ : Cardinal.{0})
    (hκ : κ ≤ Cardinal.mk P) :
    ∃ T : Set ℝ, T ⊆ P ∧ Cardinal.mk T = κ := by
  classical
  have hle : Cardinal.mk κ.out ≤ Cardinal.mk P := by
    simpa only [Cardinal.mk_out] using hκ
  obtain ⟨e⟩ := hle
  let f : κ.out → ℝ := fun x => (e x).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro x ⟨a, rfl⟩
    exact (e a).property
  · rw [Cardinal.mk_range_eq _ hf, Cardinal.mk_out]

theorem cs05_realize_infinite_degree (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ)
    (hAI : AlgebraicIndependent K (rcFamily F P)) (κ : Cardinal.{0})
    (hlo : Cardinal.aleph0 ≤ κ) (hhi : κ ≤ Cardinal.mk P) :
    ∃ T : Set ℝ, T ⊆ P ∧ Cardinal.mk T = κ ∧ rcDegree K F T = κ := by
  obtain ⟨T, hTP, hcard⟩ := cs05_subset_of_card P κ hhi
  have hT : T.Nonempty := by
    by_contra hn
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst T
    have h0 : Cardinal.mk (∅ : Set ℝ) = 0 := by simp
    rw [h0] at hcard
    exact (ne_of_gt (Cardinal.aleph0_pos.trans_le hlo)) hcard.symm
  exact ⟨T, hTP, hcard, by
    rw [cs05_degree_nonempty K F P T hTP hAI hT, hcard, max_eq_right hlo]⟩

theorem CS05_native (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ)
    (hcard : Cardinal.mk P = Cardinal.continuum)
    (hAI : AlgebraicIndependent K (rcFamily F P)) :
    rcArbitrarySpectrum K F P = rcFullSpectrum := by
  ext d
  change (∃ T : Set ℝ, T ⊆ P ∧ rcDegree K F T = d) ↔
    d = 0 ∨ Cardinal.aleph0 ≤ d ∧ d ≤ Cardinal.continuum
  constructor
  · rintro ⟨T, hTP, rfl⟩
    by_cases hn : T.Nonempty
    · rw [cs05_degree_nonempty K F P T hTP hAI hn]
      exact Or.inr ⟨le_max_left _ _, max_le Cardinal.aleph0_le_continuum
        ((Cardinal.mk_le_mk_of_subset hTP).trans_eq hcard)⟩
    · have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      subst T
      exact Or.inl (cs05_degree_empty K F)
  · rintro (rfl | ⟨hlo, hhi⟩)
    · exact ⟨∅, Set.empty_subset _, cs05_degree_empty K F⟩
    · obtain ⟨T, hTP, _, hd⟩ := cs05_realize_infinite_degree K F P hAI d hlo
        (hhi.trans_eq hcard.symm)
      exact ⟨T, hTP, hd⟩

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
