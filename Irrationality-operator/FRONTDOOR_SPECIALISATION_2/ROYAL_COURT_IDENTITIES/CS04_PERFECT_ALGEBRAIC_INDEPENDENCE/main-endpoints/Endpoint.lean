import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.NATIVE_PACKAGE.FieldCore
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Perfect

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
open MeasureTheory
universe u


structure RCCantorCopy (P : Set ℝ) : Prop where
  compact : IsCompact P
  perfect : Perfect P
  cantor : Nonempty ((ℕ → Bool) ≃ₜ P)

/-- Standard analytic perfect-set theorem; explicit pending provider. -/
def CS04AnalyticCantor : Prop :=
  ∀ S : Set ℝ, AnalyticSet S → ¬ S.Countable →
    ∃ Q : Set ℝ, Q ⊆ S ∧ RCCantorCopy Q

/-- Separate Mycielski/fusion obligation; not the entire root as input. -/
def CS04PerfectFusion (K : Type u) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ),
    RCCantorCopy Q → RCBlockNowhereDense K F Q →
    ∃ P : Set ℝ, P ⊆ Q ∧ RCCantorCopy P ∧
      AlgebraicIndependent K (rcFamily F P)

theorem cs04_cantor_nonempty {Q : Set ℝ} (hQ : RCCantorCopy Q) : Q.Nonempty := by
  obtain ⟨e⟩ := hQ.cantor
  exact ⟨(e (fun _ => false)).val, (e (fun _ => false)).property⟩

theorem cs04_cantor_card {Q : Set ℝ} (hQ : RCCantorCopy Q) :
    Cardinal.mk Q = Cardinal.continuum := by
  obtain ⟨e⟩ := hQ.cantor
  calc
    Cardinal.mk Q = Cardinal.mk (ℕ → Bool) := Cardinal.mk_congr e.toEquiv.symm
    _ = Cardinal.continuum := by
      rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.two_power_aleph0]

theorem cs04_of_providers (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hInterior : CS03EmptyInterior K) (hAnalytic : CS04AnalyticCantor)
    (hFusion : CS04PerfectFusion K)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (S : Set ℝ) (hS : S ⊆ H b σ) (ha : AnalyticSet S) (hu : ¬ S.Countable) :
    ∃ P : Set ℝ, P ⊆ S ∧ RCCantorCopy P ∧
      AlgebraicIndependent K (rcFamily (rcReadout b σ hb hs ht) P) := by
  obtain ⟨Q, hQS, hQ⟩ := hAnalytic S ha hu
  obtain ⟨P, hPQ, hP, hAI⟩ := hFusion (rcReadout b σ hb hs ht) Q hQ
    (cs03_of_emptyInterior K hInterior b σ hb hs ht Q (hQS.trans hS)
      hQ.compact hQ.perfect (cs04_cantor_nonempty hQ))
  exact ⟨P, hPQ.trans hQS, hP, hAI⟩

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
