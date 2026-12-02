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
  step2 ctx ∧ ∀ a b u, ctx.hit a u → b ∉ ctx.admitted → Real.exp (-2 * ctx.nu * ctx.horizon - 218 *
    ctx.action u) / (64 * ctx.kappa) ≤ dist a b

end

end AttackOnStokes.Bridges.M6_7
