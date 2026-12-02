import Spine.Bridges.M4_1
import Spine.Bridges.M4_5

/-! # M6.1 · GGH_SMOOTH_REFERENCE_HILBERT_DENSITY

Scope. At fixed T assume the physical Stokes map L is an onto isometry from X_T to the weighted
datum/forcing sum H_c ⊕ Y_T. Smooth solenoidal data S and smooth compatible forces C are dense
in their respective factors. Assume L⁻¹(S × C) consists of allowed smooth reference paths, with
the indicated traces.

Registered identity. closure_X(X_T^∞)=X_T; closure_X(E(S))=ran E=ker(I−E tr).

Proof status in the dossier. Derived on the registered inputs. The periodic coefficient cutoff
supplies one input. The forcing core, preservation of smooth solenoidal data by L⁻¹, and the
graph isometry need their claimed physical domains.

Dossier: endpoints/subspines/M6.1.md
-/

namespace AttackOnStokes.Bridges.M6_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  smoothData : Set A
  smoothRefs : Set X
  heat : A → X
  trace : X → A

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (ctx : Context A X)

/-- Smooth Stokes references are dense in the full finite-horizon graph X_T. Inputs:
criticalSobolevCutoff_tendsto. -/
def step1 : Prop :=
  Dense ctx.smoothRefs

/-- The pure-heat image is a closed subspace, and its smooth part is dense in that subspace. Inputs:
IsClosed.preimage_of_continuous, criticalSobolevCutoff_tendsto. -/
def step2 : Prop :=
  closure (ctx.heat '' ctx.smoothData) = Set.range ctx.heat ∧ Set.range ctx.heat = {u | ctx.heat
    (ctx.trace u) = u}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  Dense ctx.smoothRefs ∧ step2 ctx

open Set in
/-- In Stokes coordinates the pure heat slice has zero forcing. Density
in the full graph uses both factors of the data/forcing product. -/
theorem ofStokesCoordinates {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [Zero Y]
    (stokes : X ≃ₜ A × Y) (data : Set A) (forcing : Set Y) (refs : Set X)
    (hd : Dense data) (hf : Dense forcing)
    (lift : ∀ a ∈ data, ∀ f ∈ forcing, stokes.symm (a, f) ∈ refs) :
    let ctx : Context A X := ⟨data, refs, fun a => stokes.symm (a, 0), fun u => (stokes u).1⟩
    conclusion ctx ∧ IsClosed (range ctx.heat) := by
  let heat := fun a : A => stokes.symm (a, (0 : Y))
  let tr := fun u : X => (stokes u).1
  have hc : Continuous heat := stokes.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have ht : Continuous tr := continuous_fst.comp stokes.continuous
  have left : Function.LeftInverse tr heat := fun a => by simp [tr, heat]
  have embedding := left.isClosedEmbedding ht hc
  have denseRefs : Dense refs := by
    have h := stokes.symm.surjective.denseRange.dense_image stokes.symm.continuous (hd.prod hf)
    exact h.mono (by rintro _ ⟨⟨a, f⟩, ⟨ha, hf'⟩, rfl⟩; exact lift a ha f hf')
  refine ⟨⟨denseRefs, ?_, ?_⟩, embedding.isClosed_range⟩
  · change closure (heat '' data) = range heat
    rw [embedding.closure_image_eq, hd.closure_eq, image_univ]
  · change range heat = {x | heat (tr x) = x}
    ext x
    exact ⟨fun ⟨a, ha⟩ => ha ▸ congrArg heat (left a), fun hx => ⟨tr x, hx⟩⟩

end

end AttackOnStokes.Bridges.M6_1
