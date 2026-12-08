import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_UNCOUNTABLE_CARDINALITY_DETECTION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS06_MODIFIED_CH_EQUIVALENCES.SUB_PACKAGE_MAIN
import Frontdoor.ProjectAssembly
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
open MeasureTheory
universe u


/-- All conclusions refer to one and the same perfect carrier. -/
structure RCPerfectConclusion (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (S P : Set ℝ) : Prop where
  subset : P ⊆ S
  cantor_copy : RCCantorCopy P
  cardinality : Cardinal.mk P = Cardinal.continuum
  independence : AlgebraicIndependent K (rcFamily F P)
  empty_degree : rcDegree K F ∅ = 0
  exact_degrees : ∀ T : Set ℝ, T ⊆ P → T.Nonempty →
    rcDegree K F T = max Cardinal.aleph0 (Cardinal.mk T)
  arbitrary_spectrum : rcArbitrarySpectrum K F P = rcFullSpectrum
  analytic_spectrum : rcAnalyticSpectrum K F P = rcThreePointSpectrum
  ch_iff_spectra : rcCH ↔ rcArbitrarySpectrum K F P = rcAnalyticSpectrum K F P
  ch_iff_three : rcCH ↔ rcArbitrarySpectrum K F P = rcThreePointSpectrum
  ch_iff_no_intermediate : rcCH ↔
    ∀ T : Set ℝ, T ⊆ P →
      ¬ (Cardinal.aleph0 < rcDegree K F T ∧ rcDegree K F T < Cardinal.continuum)
  not_ch_iff_intermediate : ¬ rcCH ↔
    ∃ T : Set ℝ, T ⊆ P ∧ Cardinal.aleph0 < Cardinal.mk T ∧
      rcDegree K F T = Cardinal.mk T ∧ Cardinal.mk T < Cardinal.continuum

/-- Frozen target; the continuum value is not a proof premise. -/
def KINGS_CARDINAL_SPECTRUM_TARGET (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] : Prop :=
  rcMCHAnalytic ∧
  ∀ (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1),
    let F := rcReadout b σ hb hs ht
    (∀ S : Set ℝ, S ⊆ H b σ → Cardinal.aleph0 < Cardinal.mk S →
      ∀ i : DirichletLIndex,
        Cardinal.mk (Set.range (rcCoordinate F S i)) = Cardinal.mk S ∧
        Algebra.trdeg K (↥(rcGeneratedBy K (rcCoordinate F S i))) = Cardinal.mk S ∧
        rcDegree K F S = Cardinal.mk S) ∧
    (∀ S : Set ℝ, S ⊆ H b σ → AnalyticSet S → ¬ S.Countable →
      ∃ P : Set ℝ, RCPerfectConclusion K F S P ∧
        (σ = 0 → ∀ T : Set ℝ, T ⊆ P → T.Nonempty → dimH T = 0))

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
