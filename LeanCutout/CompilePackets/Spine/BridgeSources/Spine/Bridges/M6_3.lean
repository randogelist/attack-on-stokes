import Mathlib.Topology.Sequences
import Spine.Bridges.M4_3
import Spine.Bridges.M4_5
import Spine.Bridges.M3_1

/-! # M6.3 · GGH_ADMITTED_SMOOTH_DATA_DENSITY

Scope. Fix an admitted critical datum a with unique physical graph hit u. Assume the graph is
F(u)=u−Q(u,u), heat E is bounded, L_u=DF(u) has bounded inverse R, and S is dense in H_c.

Registered identity. closure_{D_T}(D_T∩S)=D_T and U(a_j)→U(a) in X_T on admitted data.

Proof status in the dossier. Derived on the registered inputs. The construction gives relative
density. Smooth realization on all the claimed domains and actual graph-hit admission come from
the upstream calibrated inputs.

Dossier: endpoints/subspines/M6.3.md
-/

namespace AttackOnStokes.Bridges.M6_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  admitted : Set A
  smoothData : Set A
  solution : A → X
  hit : A → X → Prop

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (ctx : Context A X)

/-- Every sufficiently small smooth perturbation of an admitted datum a has a nearby graph hit.
Inputs: exists_fixedPoint_of_controlled. -/
def step1 : Prop :=
  ∀ a ∈ ctx.admitted, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U ∩ ctx.smoothData, b ∈ ctx.admitted ∧
    ctx.hit b (ctx.solution b)

/-- The perturbations converge both in initial data and in the trajectory graph. Inputs: S1,
initial_classical_front_unique, criticalSobolevCutoff_tendsto. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admitted, ∃ b : ℕ → A, (∀ n, b n ∈ ctx.admitted ∩ ctx.smoothData) ∧ Filter.Tendsto b
    Filter.atTop (nhds a) ∧ Filter.Tendsto (fun n => ctx.solution (b n)) Filter.atTop (nhds
    (ctx.solution a))

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

open Filter Set in
/-- Density on the exact admitted domain. Smooth lifting applies to the same
sequence whose physical solutions converge in the trajectory graph topology. -/
theorem ofContinuousAdmittedSolution [FirstCountableTopology A]
    (ho : IsOpen ctx.admitted) (hs : Dense ctx.smoothData)
    (solutionContinuous : ContinuousOn ctx.solution ctx.admitted)
    (realizes : ∀ a ∈ ctx.admitted, ctx.hit a (ctx.solution a))
    (smoothPath : X → Prop)
    (lift : ∀ a ∈ ctx.admitted ∩ ctx.smoothData, smoothPath (ctx.solution a)) :
    conclusion ctx ∧ ∀ a ∈ ctx.admitted, ∃ b : ℕ → A,
      (∀ n, b n ∈ ctx.admitted ∩ ctx.smoothData ∧ smoothPath (ctx.solution (b n))) ∧
      Tendsto b atTop (nhds a) ∧ Tendsto (ctx.solution ∘ b) atTop (nhds (ctx.solution a)) := by
  have approximate (a : A) (ha : a ∈ ctx.admitted) :
      ∃ b : ℕ → A, (∀ n, b n ∈ ctx.admitted ∩ ctx.smoothData) ∧
        Tendsto b atTop (nhds a) ∧ Tendsto (ctx.solution ∘ b) atTop (nhds (ctx.solution a)) := by
    obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp (ho.inter_closure ⟨ha, hs a⟩)
    exact ⟨b, hb, hlim, (solutionContinuous a ha).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => (hb n).1)⟩)⟩
  refine ⟨⟨?_, approximate⟩, ?_⟩
  · intro a ha
    exact ⟨ctx.admitted, ho, ha, fun b hb => ⟨hb.1, realizes b hb.1⟩⟩
  · intro a ha
    obtain ⟨b, hb, hlim, hsol⟩ := approximate a ha
    exact ⟨b, fun n => ⟨hb n, lift _ (hb n)⟩, hlim, hsol⟩

end

end AttackOnStokes.Bridges.M6_3
