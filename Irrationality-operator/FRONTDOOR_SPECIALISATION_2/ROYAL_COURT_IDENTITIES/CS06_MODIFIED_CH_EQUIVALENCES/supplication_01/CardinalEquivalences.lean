import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS05_EXACT_TRANSCENDENCE_SPECTRUM.SUB_PACKAGE_MAIN
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


theorem cs06_ch_iff_noIntermediate :
    rcCH ↔ ∀ d ∈ rcFullSpectrum,
      ¬ (Cardinal.aleph0 < d ∧ d < Cardinal.continuum) := by
  constructor
  · intro hc d _ hmid
    change (Cardinal.continuum : Cardinal.{0}) = ℵ₁ at hc
    have h : (ℵ₁ : Cardinal.{0}) ≤ d := Cardinal.aleph_one_le_iff.mpr hmid.1
    rw [← hc] at h
    exact hmid.2.not_le h
  · intro h
    change (Cardinal.continuum : Cardinal.{0}) = ℵ₁
    apply le_antisymm ?_ Cardinal.aleph_one_le_continuum
    by_contra hn
    exact h ℵ₁ (Or.inr ⟨Cardinal.aleph0_lt_aleph_one.le,
      Cardinal.aleph_one_le_continuum⟩) ⟨Cardinal.aleph0_lt_aleph_one, lt_of_not_ge hn⟩

theorem cs06_ch_iff_full_eq_three :
    rcCH ↔ rcFullSpectrum = rcThreePointSpectrum := by
  constructor
  · intro hCH
    ext d
    change (d = 0 ∨ Cardinal.aleph0 ≤ d ∧ d ≤ Cardinal.continuum) ↔
      (d = 0 ∨ d = Cardinal.aleph0 ∨ d = Cardinal.continuum)
    constructor
    · rintro (h0 | ⟨hlo, hhi⟩)
      · exact Or.inl h0
      · by_cases he : d = Cardinal.aleph0
        · exact Or.inr (Or.inl he)
        · have hs : (ℵ₁ : Cardinal.{0}) ≤ d :=
            Cardinal.aleph_one_le_iff.mpr (lt_of_le_of_ne hlo (Ne.symm he))
          change Cardinal.continuum = (ℵ₁ : Cardinal.{0}) at hCH
          rw [← hCH] at hs
          exact Or.inr (Or.inr (le_antisymm hhi hs))
    · rintro (h0 | h0 | hc)
      · exact Or.inl h0
      · subst d
        exact Or.inr ⟨le_rfl, Cardinal.aleph0_le_continuum⟩
      · subst d
        exact Or.inr ⟨Cardinal.aleph0_le_continuum, le_rfl⟩
  · intro h
    apply cs06_ch_iff_noIntermediate.mpr
    intro d hd hmid
    rw [h] at hd
    change d = 0 ∨ d = Cardinal.aleph0 ∨ d = Cardinal.continuum at hd
    rcases hd with he | he | he
    · rw [he] at hmid
      exact (not_lt_of_ge (zero_le _)) hmid.1
    · exact (ne_of_gt hmid.1) he
    · exact (ne_of_lt hmid.2) he

theorem cs06_not_ch_iff_intermediate_subset (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ)
    (hcard : Cardinal.mk P = Cardinal.continuum)
    (hAI : AlgebraicIndependent K (rcFamily F P)) :
    ¬ rcCH ↔ ∃ T : Set ℝ, T ⊆ P ∧ Cardinal.aleph0 < Cardinal.mk T ∧
      rcDegree K F T = Cardinal.mk T ∧ Cardinal.mk T < Cardinal.continuum := by
  constructor
  · intro hn
    change (Cardinal.continuum : Cardinal.{0}) ≠ ℵ₁ at hn
    have hlt : (ℵ₁ : Cardinal.{0}) < Cardinal.continuum :=
      lt_of_le_of_ne Cardinal.aleph_one_le_continuum (Ne.symm hn)
    obtain ⟨T, hTP, hc, hd⟩ := cs05_realize_infinite_degree K F P hAI ℵ₁
      Cardinal.aleph0_lt_aleph_one.le (hlt.le.trans_eq hcard.symm)
    exact ⟨T, hTP, by rw [hc]; exact Cardinal.aleph0_lt_aleph_one,
      hd.trans hc.symm, by rw [hc]; exact hlt⟩
  · rintro ⟨T, _, hlo, _, hhi⟩ hc
    exact (cs06_ch_iff_noIntermediate.mp hc) (Cardinal.mk T)
      (Or.inr ⟨hlo.le, hhi.le⟩) ⟨hlo, hhi⟩

theorem cs06_modified_continuum (κ : Cardinal.{0})
    (hκ : Cardinal.continuum = κ) :
    rcFullSpectrum = {d | d = 0 ∨ Cardinal.aleph0 ≤ d ∧ d ≤ κ} := by
  simp only [rcFullSpectrum, hκ]

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
