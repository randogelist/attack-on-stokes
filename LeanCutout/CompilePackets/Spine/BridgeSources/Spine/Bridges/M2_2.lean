import Spine.Bridges.M2_1

/-! # M2.2 · GGH_EXACT_ADMITTED_READOUT

Scope. Take Γ=e⁻¹∘P, π̄=ι∘e, where ι:D↪S, e is the smooth-readout quotient bijection and P fixes
D.

Registered identity. π̄∘Γ=ι∘P,   (ιP)²=ιP,   Fix(π̄Γ)=ι(D_T).

Proof status in the dossier. Derived on the registered inputs. This follows for any seed
retraction on the admitted subtype. A seed trace on an outside input does not establish exact
readout of that input.

Dossier: endpoints/subspines/M2.2.md
-/

namespace AttackOnStokes.Bridges.M2_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A Q : Type*) where
  admitted : Set A
  decode : Q → A
  equiv : Q ≃ admitted
  select : A → Q
  project : A → admitted

variable {A Q : Type*} (ctx : Context A Q)

/-- Reading the representative chosen by Γ gives the retraction. Inputs: zero_strongSobolevTrace. -/
def step1 : Prop :=
  ∀ a, ctx.decode (ctx.select a) = (ctx.project a).val

/-- The fixed-point set is exactly D_T. Inputs: S1. -/
def step2 : Prop :=
  ∀ a, ctx.decode (ctx.select (ctx.decode (ctx.select a))) = ctx.decode (ctx.select a) ∧ (ctx.decode
    (ctx.select a) = a ↔ a ∈ ctx.admitted)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ (∀ a, ctx.decode (ctx.select (ctx.decode (ctx.select a))) = ctx.decode (ctx.select a))
    ∧ {a | ctx.decode (ctx.select a) = a} = ctx.admitted

end

end AttackOnStokes.Bridges.M2_2
