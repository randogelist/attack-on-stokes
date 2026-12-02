import Spine.Bridges.M1_2
import Spine.Bridges.M3_1

/-! # M2.1 · GGH_SMOOTH_QUOTIENT_READOUT

Scope. Use the native surjection π:W∞→D at the same fixed horizon, and include D into S by the
actual initial datum.

Registered identity. π̄=ι∘e,   range(π̄)=ι(D_T),   (π̄:Qrep_T→D_T)⁻¹=e⁻¹.

Proof status in the dossier. Derived on the registered inputs. The quotient bijection comes from
M1.2. The local Fourier result justifies physical equality for periodic coefficient readouts;
the factorization itself is a set identity.

Dossier: endpoints/subspines/M2.1.md
-/

namespace AttackOnStokes.Bridges.M2_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A Q : Type*) where
  admitted : Set A
  decode : Q → A
  equiv : Q ≃ admitted

variable {A Q : Type*} (ctx : Context A Q)

/-- The quotient readout factors through the actual datum inclusion. Inputs:
datumFourierCoeff_injective_continuous_periodic. -/
def step1 : Prop :=
  ∀ q, ctx.decode q = (ctx.equiv q).val

/-- The image and its inverse are explicit at the admitted subtype. Inputs: S1. -/
def step2 : Prop :=
  Set.range ctx.decode = ctx.admitted ∧ (∀ a : ctx.admitted, ctx.decode (ctx.equiv.symm a) = a.val)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ Set.range ctx.decode = ctx.admitted ∧ (∀ a : ctx.admitted, ctx.decode (ctx.equiv.symm
    a) = a.val)

end

end AttackOnStokes.Bridges.M2_1
