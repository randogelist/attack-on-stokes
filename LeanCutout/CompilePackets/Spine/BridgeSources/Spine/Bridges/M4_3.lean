import Spine.Bridges.PhysicalGraph
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Module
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

open Filter Set

variable [NormedSpace ℝ X]

/-- The quadratic graph difference is exactly its differential at the
midpoint of the two witnesses, with both bilinear terms retained. -/
theorem layerEstimateOfQuadraticResponse
    (Q : X →L[ℝ] (X →L[ℝ] X)) (L : X → X ≃L[ℝ] X)
    (graph : ∀ u, ctx.graph u = u - Q u u)
    (linear : ∀ z w, L z w = w - (Q z w + Q w z))
    (inverseBound : ∀ M z, ‖z‖ ≤ M → ‖((L z).symm : X →L[ℝ] X)‖ ≤ ctx.gamma M)
    (heat : Isometry ctx.heat) : layerEstimate ctx := by
  intro a b u v M hu hv bu bv
  let z := (1 / 2 : ℝ) • (u + v)
  have bz : ‖z‖ ≤ M := by
    calc
      ‖z‖ = (1 / 2 : ℝ) * ‖u + v‖ := by
        rw [show z = (1 / 2 : ℝ) • (u + v) from rfl, norm_smul]
        norm_num
      _ ≤ M := by linarith [norm_add_le u v]
  have hmid : L z (u - v) = ctx.graph u - ctx.graph v := by
    rw [linear, graph, graph]
    simp only [z, map_add, map_sub, map_smul, add_apply,
      sub_apply, smul_apply]
    module
  rw [hu, hv] at hmid
  have inv := congrArg (L z).symm hmid
  simp only [ContinuousLinearEquiv.symm_apply_apply] at inv
  calc
    dist u v = ‖(L z).symm (ctx.heat a - ctx.heat b)‖ := by rw [dist_eq_norm, inv]
    _ ≤ ‖((L z).symm : X →L[ℝ] X)‖ * ‖ctx.heat a - ctx.heat b‖ :=
      ((L z).symm : X →L[ℝ] X).le_opNorm _
    _ ≤ ctx.gamma M * dist a b := by
      rw [← dist_eq_norm, heat.dist_eq]
      exact mul_le_mul_of_nonneg_right (inverseBound _ _ bz) dist_nonneg

/-- At each hit the invertible differential maps a ball onto a neighborhood.
The midpoint estimate identifies any two preimages of the same datum. -/
theorem nearbyHitsOfQuadraticResponse [CompleteSpace X]
    (Q : X →L[ℝ] (X →L[ℝ] X)) (L : X → X ≃L[ℝ] X)
    (graph : ∀ u, ctx.graph u = u - Q u u)
    (linear : ∀ z w, L z w = w - (Q z w + Q w z))
    (estimate : layerEstimate ctx) (heat : Continuous ctx.heat) : step1 ctx := by
  intro a u hit
  have id' := hasStrictFDerivAt_id (𝕜 := ℝ) u
  have hder : HasStrictFDerivAt ctx.graph (L u : X →L[ℝ] X) u := by
    rw [show ctx.graph = fun x => x - Q x x from funext graph]
    convert id'.sub (Q.hasStrictFDerivAt_of_bilinear id' id') using 1 <;> first | rfl | ext w
    change L u w = w - (Q u w + Q w u)
    exact linear u w
  have img : ctx.graph '' Metric.ball u 1 ∈ 𝓝 (ctx.graph u) := by
    rw [← hder.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (Metric.ball_mem_nhds _ zero_lt_one)
  rw [hit] at img
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((heat.tendsto a) img)
  refine ⟨r, 1, hr, zero_lt_one, ?_⟩
  intro b hb
  obtain ⟨v, hv, heq⟩ := hball (show b ∈ Metric.ball a r from hb)
  refine ⟨v, ⟨hv, heq⟩, ?_⟩
  intro w hw
  exact uniqueInLayer ctx estimate hw.2 heq (le_max_left ‖w‖ ‖v‖) (le_max_right _ _)

/-- Assemble the bounded-layer theorem after calibrating the quadratic graph,
its trace and the smooth solution readout on the chosen physical domain. -/
theorem conclusionOfQuadraticResponse [CompleteSpace X]
    (Q : X →L[ℝ] (X →L[ℝ] X)) (L : X → X ≃L[ℝ] X)
    (graph : ∀ u, ctx.graph u = u - Q u u)
    (linear : ∀ z w, L z w = w - (Q z w + Q w z))
    (inverseBound : ∀ M z, ‖z‖ ≤ M → ‖((L z).symm : X →L[ℝ] X)‖ ≤ ctx.gamma M)
    (heat : Isometry ctx.heat)
    (graphTrace : ∀ u, ctx.trace (ctx.graph u) = ctx.trace u)
    (heatTrace : ∀ a, ctx.trace (ctx.heat a) = a)
    (readout : ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothData a →
      ctx.smoothPath u ∧ ctx.normalizedPressure u) : conclusion ctx := by
  have estimate := layerEstimateOfQuadraticResponse ctx Q L graph linear inverseBound heat
  have hgraph : Continuous ctx.graph := by
    rw [show ctx.graph = fun x => x - Q x x from funext graph]
    fun_prop
  refine ⟨estimate, nearbyHitsOfQuadraticResponse ctx Q L graph linear estimate heat.continuous,
    limitOfBoundedHits ctx estimate hgraph heat.continuous,
    fun u a hit hs => (readout u a hit hs).1, ?_⟩
  intro u a hit hs
  exact ⟨(graphTrace u).symm.trans ((congrArg ctx.trace hit).trans (heatTrace a)),
    (readout u a hit hs).2⟩

end

end AttackOnStokes.Bridges.M4_3

namespace AttackOnStokes.Bridges.M4_3

open PhysicalGraph FourierPressure MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

variable {A F X K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} {d : ℕ}

def physicalContext (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (T : ℝ)
    (k : Fin d → Ω → ℂ) (C : X →L[ℝ] Lp K 2 μ) (translations : Translation k C S B)
    (velocity : X → ℝ → Vec d → Vec d) (pressure : PressureReadout d μ' S B velocity)
    (gamma : ℝ → ℝ) : Context A X where
  graph u := u-M4_2.signedDuhamel S B u u
  heat := PhysicalGraph.heat S
  gamma := gamma
  smoothData a := ∀ j, translations.dataOrder a j
  smoothPath u := ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => velocity u z.1 z.2) (Icc 0 T ×ˢ univ)
  normalizedPressure := pressure.equation
  trace u := (S u).1

/-- Bounded-layer convergence and local openness for the physical Fourier
graph, with joint spacetime smoothness, the same native trace and the
normalized pressure-form equation at the actual limiting datum. -/
theorem physicalContinuation {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)] (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    (T : ℝ) (hT : 0 < T) (k : Fin d → Ω → ℂ) (C : X →L[ℝ] Lp K 2 μ)
    (tr : Translation k C S B) (velocity : X → ℝ → Vec d → Vec d)
    (pr : PressureReadout d μ' S B velocity) (cal : Scale E (Vec d) (Vec d) S B 0 T k C velocity)
    (L : X → X ≃L[ℝ] X) (linear : ∀ u v, L u v = M4_2.differential (M4_2.signedDuhamel S B) u v)
    (Γ : ℝ → ℝ) (bound : ∀ R u, ‖u‖ ≤ R → ‖((L u).symm : X →L[ℝ] X)‖ ≤ Γ R)
    (isometry : Isometry (PhysicalGraph.heat S)) :
    let c := physicalContext S B T k C tr velocity pr Γ
    conclusion c ∧ (∀ u a, c.graph u = c.heat a → c.trace u = a ∧ pr.equation u) ∧
      (∀ a u, c.graph u = c.heat a → ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ b, dist b a < r →
        ∃! v, (dist v u < s ∧ c.graph v = c.heat b) ∧ c.trace v = b ∧ pr.equation v) := by
  let c := physicalContext S B T k C tr velocity pr Γ
  let Q := M4_2.signedDuhamel S B
  have pressure u a (h : c.graph u = c.heat a) : c.trace u = a ∧ pr.equation u :=
    ⟨(PhysicalGraph.exactHit S B h).1,pr.atHit h⟩
  have result : conclusion c := by
    apply conclusionOfQuadraticResponse c Q L (fun _ => rfl) linear bound isometry
    · intro u
      change (S (u-M4_2.signedDuhamel S B u u)).1 = (S u).1
      rw [map_sub,M4_2.signedDuhamel_forcing]; simp
    · intro a
      change (S (S.symm (a,0))).1 = _
      rw [S.apply_symm_apply]
    · intro u a hit hs
      exact ⟨cal.smoothOfOrders hT hit (fun j => tr.gain hit (L u) (linear u) j (hs j)),pr.atHit hit⟩
  refine ⟨result,pressure,?_⟩
  intro a u hit
  obtain ⟨r,s,hr,hs,openBall⟩ := result.2.1 a u hit
  refine ⟨r,s,hr,hs,?_⟩
  intro b hb
  obtain ⟨v,hv,unique⟩ := openBall b hb
  exact ⟨v,⟨hv,pressure _ _ hv.2⟩,fun w hw => unique _ hw.1⟩

end
end AttackOnStokes.Bridges.M4_3

#print axioms AttackOnStokes.Bridges.M4_3.physicalContinuation
