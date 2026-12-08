import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS06_MODIFIED_CH_EQUIVALENCES.supplication_01.CardinalEquivalences
import Mathlib.Analysis.Real.Cardinality

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
open MeasureTheory
universe u


def rcAnalyticSpectrum (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ) : Set Cardinal.{0} :=
  {d | ∃ T : Set ℝ, T ⊆ P ∧ AnalyticSet T ∧ rcDegree K F T = d}

def rcMCHAnalytic : Prop :=
  ∀ T : Set ℝ, AnalyticSet T → T.Countable ∨ Cardinal.mk T = Cardinal.continuum

theorem cs06_mch_of_analyticCantor (hA : CS04AnalyticCantor) : rcMCHAnalytic := by
  intro T ha
  by_cases hc : T.Countable
  · exact Or.inl hc
  · obtain ⟨Q, hQT, hQ⟩ := hA T ha hc
    exact Or.inr (le_antisymm
      ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_real)
      ((cs04_cantor_card hQ).ge.trans (Cardinal.mk_le_mk_of_subset hQT)))

theorem cs06_analytic_spectrum (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hA : CS04AnalyticCantor) (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ)
    (hP : RCCantorCopy P) (hAI : AlgebraicIndependent K (rcFamily F P)) :
    rcAnalyticSpectrum K F P = rcThreePointSpectrum := by
  ext d
  change (∃ T : Set ℝ, T ⊆ P ∧ AnalyticSet T ∧ rcDegree K F T = d) ↔
    d = 0 ∨ d = Cardinal.aleph0 ∨ d = Cardinal.continuum
  constructor
  · rintro ⟨T, hTP, ha, rfl⟩
    by_cases hn : T.Nonempty
    · rw [cs05_degree_nonempty K F P T hTP hAI hn]
      rcases cs06_mch_of_analyticCantor hA T ha with hc | hc
      · exact Or.inr (Or.inl (max_eq_left hc.le_aleph0))
      · rw [hc, max_eq_right Cardinal.aleph0_le_continuum]
        exact Or.inr (Or.inr rfl)
    · have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      subst T
      exact Or.inl (cs05_degree_empty K F)
  · rintro (rfl | rfl | rfl)
    · exact ⟨∅, Set.empty_subset _, analyticSet_empty, cs05_degree_empty K F⟩
    · obtain ⟨x, hx⟩ := cs04_cantor_nonempty hP
      have hsub : ({x} : Set ℝ) ⊆ P := by
        intro y hy
        have hy' : y = x := hy
        simpa [hy'] using hx
      refine ⟨{x}, hsub, isClosed_singleton.analyticSet, ?_⟩
      rw [cs05_degree_nonempty K F P {x} hsub hAI ⟨x, rfl⟩]
      exact max_eq_left (Set.countable_singleton x).le_aleph0
    · refine ⟨P, Subset.rfl, hP.compact.isClosed.analyticSet, ?_⟩
      rw [cs05_degree_nonempty K F P P Subset.rfl hAI (cs04_cantor_nonempty hP),
        cs04_cantor_card hP, max_eq_right Cardinal.aleph0_le_continuum]

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
