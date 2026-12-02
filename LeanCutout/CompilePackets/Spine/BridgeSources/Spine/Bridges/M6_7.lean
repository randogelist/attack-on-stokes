import Spine.M07.RegularRepresentation
import Spine.Bridges.M6_6
import Spine.Bridges.M4_3

/-! # M6.7 · GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES

Scope. At fixed T let a_* be an accessible endpoint, hence outside the open D. At native exact
graph hits assume two-sided inverses R_u with ‖R_u‖≤M_B whenever ‖u‖≤B. Heat E and bilinear Q
are bounded and calibrated.

Registered identity. a_j→a_*∈F_acc forces ‖u_j‖_X→∞; with the action estimate,
‖a−a_*‖≥(64κ_T)⁻¹exp(−2νT−218Z_T(u)).

Proof status in the dossier. Derived on the registered inputs. The fixed-point input gives a
neighborhood only after bounded-layer inverse control. Existence of an endpoint and an ambient
uniform bound on the action remain separate.

Dossier: endpoints/subspines/M6.7.md
-/

namespace AttackOnStokes.Bridges.M6_7

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  admitted : Set A
  accessible : Set A
  hit : A → X → Prop
  nu : ℝ
  horizon : ℝ
  kappa : ℝ
  action : X → ℝ

variable {A X : Type*} [MetricSpace A] [NormedAddCommGroup X] (ctx : Context A X)

/-- A bounded response layer admits a uniform neighborhood of each of its data. Inputs:
exists_fixedPoint_of_controlled. -/
def step1 : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ r : ℝ, 0 < r ∧ ∀ a u, ctx.hit a u → ‖u‖ ≤ M → Metric.ball a r ⊆ ctx.admitted

/-- All witnesses on any admitted sequence converging to a finite accessible endpoint escape every
bounded layer. Inputs: S1. -/
def step2 : Prop :=
  ∀ (a : ℕ → A) (u : ℕ → X) b, b ∈ ctx.accessible → (∀ n, ctx.hit (a n) (u n)) → Filter.Tendsto a
    Filter.atTop (nhds b) → Filter.Tendsto (fun n => ‖u n‖) Filter.atTop Filter.atTop

/-- In the action-calibrated M6 context, distance to a missing datum has an explicit positive lower
bound at each admitted center. Inputs: S1. -/
def step3 : Prop :=
  ∀ a b u, ctx.hit a u → b ∉ ctx.admitted → Real.exp (-2 * ctx.nu * ctx.horizon - 218 * ctx.action
    u) / (64 * ctx.kappa) ≤ dist a b

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

open Filter Metric Set in
/-- Uniform inverse bounds on bounded trajectory layers give a common admission
radius. At each hit the action bound gives the explicit obstruction distance. -/
theorem ofBoundedResponses {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A →L[ℝ] X) (hheat : Isometry heat)
    (D F : Set A) (outside : Disjoint F D)
    (calibrated : ∀ a, GGHGraphRegular Q heat a ↔ a ∈ D)
    (R : X → X →L[ℝ] X) (κ ν T : ℝ) (action : X → ℝ)
    (hκ : 0 < κ) (boundQ : ‖Q‖ ≤ κ)
    (inverse : ∀ a u, criticalDuhamelGraph Q u = heat a →
      ∀ e, gghLinearized Q u (R u e) = e)
    (layers : ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ a u,
      criticalDuhamelGraph Q u = heat a → ‖u‖ ≤ M → ‖R u‖ ≤ B)
    (actionBound : ∀ a u, criticalDuhamelGraph Q u = heat a →
      ‖R u‖ ≤ 4 * Real.exp (ν * T + 109 * action u)) :
    conclusion (⟨D, F, fun a u => criticalDuhamelGraph Q u = heat a, ν, T, κ, action⟩ : Context A X) := by
  let c : Context A X := ⟨D, F, fun a u => criticalDuhamelGraph Q u = heat a, ν, T, κ, action⟩
  have recover (a b : A) (u : X) (hit : criticalDuhamelGraph Q u = heat a)
      (small : 4 * κ * ‖R u‖ ^ 2 * dist a b < 1) : b ∈ D := by
    apply (calibrated b).mp
    apply criticalResponse_targetHit Q
    let P := (ContinuousLinearMap.compL ℝ X X X (R u)).comp Q
    refine ⟨u, R u, P, ‖R u‖ * κ, inverse a u hit, fun _ _ => rfl, ?_, ?_⟩
    · intro x z
      calc
        ‖P x z‖ ≤ ‖R u‖ * ‖Q x z‖ := (R u).le_opNorm _
        _ ≤ ‖R u‖ * (κ * ‖x‖ * ‖z‖) := by gcongr; exact (Q.le_opNorm₂ _ _).trans (by gcongr)
        _ = _ := by ring
    · refine ⟨mul_nonneg (norm_nonneg _) hκ.le, norm_nonneg _, ?_⟩
      rw [criticalResponseGauge, hit]
      have hd : ‖heat b - heat a‖ = dist a b := by rw [← dist_eq_norm, hheat.dist_eq, dist_comm]
      calc
        _ ≤ 4 * (‖R u‖ * κ) * (‖R u‖ * dist a b) := by
          gcongr
          exact (R u).le_opNorm _ |>.trans_eq (by rw [hd])
        _ = _ := by ring
        _ < 1 := small
  have radius : step1 c := by
    intro M hM
    obtain ⟨B,hB,hbound⟩ := layers M hM
    have pos : 0 < 4 * κ * B ^ 2 := by positivity
    refine ⟨1 / (4 * κ * B ^ 2), by positivity, ?_⟩
    intro a u hit hu b hb
    apply recover a b u hit
    have near : dist a b < 1 / (4 * κ * B ^ 2) := by simpa [mem_ball, dist_comm] using hb
    have le : 4 * κ * ‖R u‖ ^ 2 * dist a b ≤ 4 * κ * B ^ 2 * dist a b := by
      gcongr; exact hbound a u hit hu
    exact le.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ pos).mp near)
  refine ⟨radius, ?_, ?_⟩
  · intro a u b hb hits converges
    apply Filter.tendsto_atTop.2
    intro K
    obtain ⟨r, hr, cover⟩ := radius (max 0 K) (le_max_left _ _)
    filter_upwards [Metric.tendsto_nhds.mp converges r hr] with n hn
    by_contra! bounded
    apply Set.disjoint_left.mp outside hb
    exact cover _ _ (hits n) (bounded.le.trans (le_max_right _ _)) (by simpa [mem_ball, dist_comm] using hn)
  · intro a b u hit missing
    have floor : 1 ≤ 4 * κ * ‖R u‖ ^ 2 * dist a b :=
      le_of_not_gt (fun h => missing (recover a b u hit h))
    let v := ν * T + 109 * action u
    have hi : ‖R u‖ ≤ 4 * Real.exp v := actionBound a u hit
    have scale : 1 ≤ 4 * κ * (4 * Real.exp v) ^ 2 * dist a b := by
      apply floor.trans
      gcongr
    have hexp : Real.exp (-2 * ν * T - 218 * action u) = (Real.exp v ^ 2)⁻¹ := by
      rw [show -2 * ν * T - 218 * action u = -(v + v) by dsimp [v]; ring,
        Real.exp_neg, Real.exp_add, pow_two]
    change Real.exp (-2 * ν * T - 218 * action u) / (64 * κ) ≤ dist a b
    rw [hexp, inv_eq_one_div, div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [scale]

end

end AttackOnStokes.Bridges.M6_7
