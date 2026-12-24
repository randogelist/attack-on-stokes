import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.supplication_02.RectangleIndependence
import Frontdoor.PerfectCardinality
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Tactic.Linarith

/-! Royal Court CS03. Prepared theorem source; no new native evidence. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u

/-- Every nonempty relative open set in a perfect real set is uncountable.
A smaller ball has perfect closure lying inside the original open patch. -/
theorem cs03_perfect_open_uncountable (Q : Set ℝ) (hQ : Perfect Q)
    (U : Set Q) (hU : IsOpen U) (hne : U.Nonempty) : ¬ U.Countable := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let D := closure (Metric.ball x.val (ε/2) ∩ Q)
  have hD : Perfect D ∧ D.Nonempty :=
    hQ.closure_nhds_inter x.val x.property
      (Metric.mem_ball_self (by linarith)) Metric.isOpen_ball
  have hDC : D ⊆ Metric.closedBall x.val (ε/2) ∩ Q := by
    apply closure_minimal
    · exact Set.inter_subset_inter Metric.ball_subset_closedBall (fun _ hy => hy)
    · exact Metric.isClosed_closedBall.inter hQ.closed
  have hDU : D ⊆ ((↑) : Q → ℝ) '' U := by
    intro y hy
    have hy' := hDC hy
    let z : Q := ⟨y, hy'.2⟩
    have hz : z ∈ Metric.ball x ε := by
      change dist y x.val < ε
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy'.1) (by linarith)
    exact ⟨z, hball hz, rfl⟩
  intro hCount
  have hdCount : D.Countable := (hCount.image ((↑) : Q → ℝ)).mono hDU
  have hdCard := cardinality_eq_continuum_of_perfect hD.1 hD.2
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum)
    (hdCard ▸ hdCount.le_aleph0)

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
