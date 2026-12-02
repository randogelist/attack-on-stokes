import Spine.Bridges.M1_1

/-! # M1.2 · GGH_QUOTIENT_RETRACTION_SURJECTION

Scope. M1.1 gives a surjective readout π:W∞→D, where D=Dᶜ∩S, and a certified seed d₀∈D is fixed.

Registered identity. e:W_T^∞/∼ ≃ D_T,   Γ=e⁻¹P:S↠Qrep_T,   Γ⁻¹(e⁻¹d₀)={ιd₀}∪(S∖ι(D_T)).

Proof status in the dossier. Derived on the registered inputs. This is a set-theoretic
construction from a surjective admitted readout and a seed; the zero theorem supplies a concrete
periodic seed. Inputs outside D_T are assigned that seed.

Dossier: endpoints/subspines/M1.2.md
-/

namespace AttackOnStokes.Bridges.M1_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A W Q : Type*) where
  admitted : Set A
  trace : W → A
  quotient : W → Q
  equiv : Q ≃ admitted
  seed : admitted
  project : A → admitted
  select : A → Q

variable {A W Q : Type*} (ctx : Context A W Q)

/-- Equality of readouts gives a quotient bijection e:Qrep_T→D_T. Inputs:
datumFourierCoeff_injective_continuous_periodic. -/
def step1 : Prop :=
  (∀ u v, ctx.quotient u = ctx.quotient v ↔ ctx.trace u = ctx.trace v) ∧ (∀ w, (ctx.equiv
    (ctx.quotient w)).val = ctx.trace w) ∧ Function.Surjective ctx.quotient

/-- A certified d₀∈D_T supplies a total surjection from S. Inputs: S1, ZERO_DATUM_GLOBAL_REGULARITY. -/
def step2 : Prop :=
  ctx.select = ctx.equiv.symm ∘ ctx.project ∧ Function.Surjective ctx.select

/-- Only the seed fibre contains discarded inputs. Inputs: S2. -/
def step3 : Prop :=
  ∀ a, ctx.select a = ctx.equiv.symm ctx.seed ↔ a = ctx.seed.val ∨ a ∉ ctx.admitted

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ctx.select = ctx.equiv.symm ∘ ctx.project ∧ Function.Surjective ctx.select ∧ step3 ctx

end

end AttackOnStokes.Bridges.M1_2
