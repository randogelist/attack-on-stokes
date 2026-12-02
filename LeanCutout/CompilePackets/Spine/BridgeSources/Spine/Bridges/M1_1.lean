import Spine.Bridges.M3_1
import Spine.Bridges.M4_5

/-! # M1.1 · GGH_SMOOTH_READOUT_RESTRICTION

Scope. Fix ν,T, the native critical graph F(u)=u−Q(u,u), heat lift E, and the smooth core S.
Assume M3.1 equates graph regularity with the physical regular domain Dᶜ, bounded two-sided
linearized inverses at exact hits, and smooth graph-reference density in M4.5.

Registered identity. π(W_T^∞)=D_T=D_Tᶜ∩S, with π(w)=tr(v)+(a−tr(v))=a for the witness
constructed from a.

Proof status in the dossier. Derived on the registered inputs. Onto the fixed-horizon admitted
domain, assuming critical graph/physical equivalence, native response invertibility and
graph-reference density. The source contraction and single-order density have narrower
hypotheses than these native inputs.

Dossier: endpoints/subspines/M1.1.md
-/

namespace AttackOnStokes.Bridges.M1_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A W : Type*) where
  critical : Set A
  smoothData : Set A
  smoothWitness : W → Prop
  strict : W → Prop
  readout : W → A

variable {A W : Type*} (ctx : Context A W)

/-- Smooth admission is the smooth part of the critical domain. -/
def Context.admitted : Set A := ctx.critical ∩ ctx.smoothData

/-- Smooth witness soundness gives π(W_T^∞) ⊆ D_T. Inputs: exists_mild_solution,
LocalSobolevFlow.initialClassicalFront. -/
def step1 : Prop :=
  ∀ w, ctx.smoothWitness w → ctx.readout w ∈ ctx.admitted

/-- Smooth approximation produces a strict certificate for each a∈D_T. Inputs:
smooth_representatives_dense. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admitted, ∃ w, ctx.smoothWitness w ∧ ctx.strict w ∧ ctx.readout w = a

/-- The certificate reads out the prescribed datum exactly. Inputs: S2, mild_solution_initial,
LocalSobolevFlow.initial_eq. -/
def step3 : Prop :=
  ∀ a ∈ ctx.admitted, ∃ w, ctx.smoothWitness w ∧ ctx.readout w = a

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ctx.readout '' {w | ctx.smoothWitness w} = ctx.admitted ∧ ctx.admitted = ctx.critical ∩
    ctx.smoothData

theorem ofStrictWitnesses (sound : step1 ctx) (cover : step2 ctx) : conclusion ctx := by
  refine ⟨Set.Subset.antisymm ?_ ?_, rfl⟩
  · rintro a ⟨w, hw, rfl⟩
    exact sound w hw
  · intro a ha
    obtain ⟨w, hw, _, hread⟩ := cover a ha
    exact ⟨w, hw, hread⟩

end

end AttackOnStokes.Bridges.M1_1
