import Spine.Bridges.M2_2

/-! # M2.3 · GGH_ADMITTED_INJECTIVITY

Scope. Assume the native data retraction P:S→D, the quotient bijection e and Γ=e⁻¹∘P. No
full-coverage hypothesis is used for the admitted restriction.

Registered identity. Γι=e⁻¹,   Injective(Γ:S→Qrep_T) ⇔ ι(D_T)=S.

Proof status in the dossier. Derived on the registered inputs. The equivalence is conditional
algebra about the registered retraction. Neither the zero witness nor injectivity of the
quotient readout establishes coverage.

Dossier: endpoints/subspines/M2.3.md
-/

namespace AttackOnStokes.Bridges.M2_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A Q : Type*) where
  admitted : Set A
  equiv : Q ≃ admitted
  select : A → Q

variable {A Q : Type*} (ctx : Context A Q)

/-- The admitted restriction Γι is bijective. -/
def step1 : Prop :=
  (∀ a : ctx.admitted, ctx.select a.val = ctx.equiv.symm a) ∧ Function.Bijective (fun a :
    ctx.admitted => ctx.select a.val)

/-- Ambient injectivity forces full coverage. Inputs: ZERO_DATUM_GLOBAL_REGULARITY. -/
def step2 : Prop :=
  Function.Injective ctx.select → ∀ a, a ∈ ctx.admitted

/-- Full coverage implies ambient injectivity. -/
def step3 : Prop :=
  (∀ a, a ∈ ctx.admitted) → Function.Injective ctx.select

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ a : ctx.admitted, ctx.select a.val = ctx.equiv.symm a) ∧ (Function.Injective ctx.select ↔ ∀ a,
    a ∈ ctx.admitted)

end

end AttackOnStokes.Bridges.M2_3
