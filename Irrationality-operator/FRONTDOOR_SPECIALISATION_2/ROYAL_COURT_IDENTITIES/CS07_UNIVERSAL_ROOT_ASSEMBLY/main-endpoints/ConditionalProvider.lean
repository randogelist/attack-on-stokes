import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.NATIVE_PACKAGE.Core

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
open MeasureTheory
universe u


theorem cs07_perfect_conclusion (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hA : CS04AnalyticCantor) (F : ℝ → DirichletLIndex → ℂ) (S P : Set ℝ)
    (hPS : P ⊆ S) (hP : RCCantorCopy P)
    (hAI : AlgebraicIndependent K (rcFamily F P)) :
    RCPerfectConclusion K F S P := by
  have hcard := cs04_cantor_card hP
  have hfull := CS05_native K F P hcard hAI
  have hanalytic := cs06_analytic_spectrum K hA F P hP hAI
  refine {
    subset := hPS
    cantor_copy := hP
    cardinality := hcard
    independence := hAI
    empty_degree := cs05_degree_empty K F
    exact_degrees := fun T hTP hn => cs05_degree_nonempty K F P T hTP hAI hn
    arbitrary_spectrum := hfull
    analytic_spectrum := hanalytic
    ch_iff_spectra := ?_
    ch_iff_three := ?_
    ch_iff_no_intermediate := ?_
    not_ch_iff_intermediate := cs06_not_ch_iff_intermediate_subset K F P hcard hAI
  }
  · rw [hfull, hanalytic]
    exact cs06_ch_iff_full_eq_three
  · rw [hfull]
    exact cs06_ch_iff_full_eq_three
  · rw [cs06_ch_iff_noIntermediate]
    constructor
    · intro h T hTP
      apply h (rcDegree K F T)
      rw [← hfull]
      exact ⟨T, hTP, rfl⟩
    · intro h d hd
      rw [← hfull] at hd
      obtain ⟨T, hTP, rfl⟩ := hd
      exact h T hTP

/-- The exact final statement with all remaining proof inputs exposed. -/
theorem KINGS_CARDINAL_SPECTRUM_THEOREM_of_providers
    (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hInterior : CS03EmptyInterior K)
    (hAnalytic : CS04AnalyticCantor)
    (hFusion : CS04PerfectFusion K) :
    KINGS_CARDINAL_SPECTRUM_TARGET K := by
  refine ⟨cs06_mch_of_analyticCantor hAnalytic, ?_⟩
  intro b σ hb hs ht
  dsimp only
  constructor
  · intro S hS hunc i
    exact CS02_native K b σ hb hs ht S hS hunc i
  · intro S hS ha hu
    obtain ⟨P, hPS, hP, hAI⟩ :=
      cs04_of_providers K hInterior hAnalytic hFusion b σ hb hs ht S hS ha hu
    refine ⟨P, cs07_perfect_conclusion K hAnalytic _ S P hPS hP hAI, ?_⟩
    intro hzero T hTP _
    apply le_antisymm ?_ bot_le
    calc
      dimH T ≤ dimH (H b σ) := dimH_mono (hTP.trans (hPS.trans hS))
      _ = 0 := by
        rw [(frontdoor_native b hb).dimension σ hs ht, hzero]
        simp

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
