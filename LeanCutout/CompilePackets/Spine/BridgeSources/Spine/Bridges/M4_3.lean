import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Spine.Bridges.M4_2
import Spine.Bridges.M4_5

/-! # M4.3 · GGH_NATIVE_BOUNDED_LAYER_CONTINUATION

Scope. Take M4.1–M4.2 at fixed T, the two-sided inverse of L_z=I−Q(z,·)−Q(·,z) bounded by K_M
whenever ‖z‖≤M, and native uniqueness and critical-to-strong readout in the stated class.

Registered identity. F(u_i)=E(a_i), ‖u_i‖≤M imply ‖u_i−u_j‖≤Γ(M)‖a_i−a_j‖. If a_i→a, then u_i→u
and F(u)=E(a).

Proof status in the dossier. Derived on the registered inputs. This proves graph openness and
closure of uniformly bounded witnesses, with strong physical readout at the limiting datum. No
bound on witnesses approaching an arbitrary ambient boundary follows.

Dossier: endpoints/subspines/M4.3.md
-/

namespace AttackOnStokes.Bridges.M4_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  graph : X → X
  heat : A → X
  gamma : ℝ → ℝ
  smoothData : A → Prop
  smoothPath : X → Prop
  normalizedPressure : X → Prop
  trace : X → A

variable {A X : Type*} [MetricSpace A] [NormedAddCommGroup X] (ctx : Context A X)

/-- At an existing hit F(u)=E(a), nearby data give unique nearby graph trajectories. -/
def step1 : Prop :=
  ∀ a u, ctx.graph u = ctx.heat a → ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ b, dist b a < r → ∃! v, dist v u <
    s ∧ ctx.graph v = ctx.heat b

/-- Limits of bounded witnesses realize the exact limiting datum. -/
def layerEstimate : Prop :=
  ∀ a b u v M, ctx.graph u = ctx.heat a → ctx.graph v = ctx.heat b →
    ‖u‖ ≤ M → ‖v‖ ≤ M → dist u v ≤ ctx.gamma M * dist a b

def step2 : Prop :=
  ∀ (a : ℕ → A) (u : ℕ → X) b M, (∀ n, ctx.graph (u n) = ctx.heat (a n) ∧ ‖u n‖ ≤ M) →
    Filter.Tendsto a Filter.atTop (nhds b) →
      ∃! v, Filter.Tendsto u Filter.atTop (nhds v) ∧ ctx.graph v = ctx.heat b ∧ ‖v‖ ≤ M

/-- The same graph hit at a smooth limiting datum has strong readout. Inputs: S2,
local_sobolev_curves_joint_spacetime_smooth. -/
def step3 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothData a → ctx.smoothPath u

/-- The physical solution constituting that readout has the same initial value and a fixed pressure
gauge. Inputs: S3, leray_recovery, norm_rieszSymbol_le. -/
def step4 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothData a → ctx.trace u = a ∧ ctx.normalizedPressure u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  layerEstimate ctx ∧ step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

/-- Two hits in one bounded layer over the same datum have the same trajectory. -/
theorem uniqueInLayer (estimate : layerEstimate ctx) {a : A} {u v : X} {M : ℝ}
    (hu : ctx.graph u = ctx.heat a) (hv : ctx.graph v = ctx.heat a)
    (bu : ‖u‖ ≤ M) (bv : ‖v‖ ≤ M) : u = v := by
  apply dist_eq_zero.mp
  exact le_antisymm (by simpa using estimate a a u v M hu hv bu bv) dist_nonneg

/-- Completeness and continuity take the bounded-layer estimate to a unique limit on that layer. -/
theorem limitOfBoundedHits [CompleteSpace X] (estimate : layerEstimate ctx)
    (graphContinuous : Continuous ctx.graph) (heatContinuous : Continuous ctx.heat) : step2 ctx := by
  intro a u b M hits ha
  let K := max 1 (ctx.gamma M)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cauchy : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / K) (div_pos hε hK)
    refine ⟨N, ?_⟩
    intro i hi j hj
    calc
      dist (u i) (u j) ≤ ctx.gamma M * dist (a i) (a j) :=
        estimate _ _ _ _ M (hits i).1 (hits j).1 (hits i).2 (hits j).2
      _ ≤ K * dist (a i) (a j) := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      _ < ε := by simpa [mul_comm] using (lt_div_iff₀ hK).mp (hN i hi j hj)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete cauchy
  have heq : (fun n => ctx.graph (u n)) = (fun n => ctx.heat (a n)) := funext fun n => (hits n).1
  have hgu : Filter.Tendsto (fun n => ctx.graph (u n)) Filter.atTop (nhds (ctx.graph v)) :=
    (graphContinuous.tendsto v).comp hv
  rw [heq] at hgu
  have hit := tendsto_nhds_unique hgu ((heatContinuous.tendsto b).comp ha)
  have bound : ‖v‖ ≤ M := le_of_tendsto hv.norm (Filter.Eventually.of_forall fun n => (hits n).2)
  exact ⟨v, ⟨hv, hit, bound⟩, fun w hw => tendsto_nhds_unique hw.1 hv⟩

end

end AttackOnStokes.Bridges.M4_3
