import Spine.Bridges.M5_1
import Spine.Bridges.M5_2

/-! # M5.3 · GGH_TRANSPORTED_TANGENT_LIE_METRIC

Scope. M5.1 gives the continuous smooth-core bracket. M5.2 gives Jₐ:S→gₐ with inverse trace and
a bounded critical extension, in the calibrated graph inner product.

Registered identity. [J_a h,J_a k]_a=J_a[h,k],   g_a(h,k)=⟨J_a h,J_a k⟩_X,   g_a(h,h)=‖h‖²+‖C_a
h‖².

Proof status in the dossier. Derived on the registered inputs. The smooth Lie representation and
inner-product pullback use M5.1–M5.2 and the registered scaled Stokes isometry. The tangent
bracket is defined on smooth vectors; the equivalent completed norm is a critical Hilbert-space
statement.

Dossier: endpoints/subspines/M5.3.md
-/

namespace AttackOnStokes.Bridges.M5_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  admitted : Set A
  tangent : A → A → X
  correction : A → A → X
  bracket : A → A → A
  transported : A → X → X → X
  metric : A → A → A → ℝ
  criticalNorm : A → ℝ

variable {A X : Type*} [TopologicalSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X] (ctx : Context A X)

/-- Transport through J_a gives a Lie bracket on the smooth tangent fibre. Inputs:
advectionField_field. -/
def step1 : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h k, ctx.transported a (ctx.tangent a h) (ctx.tangent a k) = ctx.tangent a
    (ctx.bracket h k)

/-- The graph inner product gives a positive-definite weak Hilbert metric. Inputs: familyNorm_sq. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h k, ctx.metric a h k = ⟪ctx.tangent a h, ctx.tangent a k⟫_ℝ ∧ ctx.metric a
    h h = ctx.criticalNorm h ^ 2 + ‖ctx.correction a h‖ ^ 2

/-- The metric varies continuously on the chart. Inputs: S2. -/
def step3 : Prop :=
  ∀ h k, ContinuousOn (fun a => ctx.metric a h k) ctx.admitted

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h k, ctx.transported a (ctx.tangent a h) (ctx.tangent a k) = ctx.tangent a
    (ctx.bracket h k) ∧ ctx.metric a h k = ⟪ctx.tangent a h, ctx.tangent a k⟫_ℝ ∧ ctx.metric a h h =
    ctx.criticalNorm h ^ 2 + ‖ctx.correction a h‖ ^ 2

end

end AttackOnStokes.Bridges.M5_3
