import Spine.Bridges.EH04
import Spine.Bridges.DU02

/-! # EH05 · GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE

Scope. Assume the fixed-horizon native readout, small-ball admission, openness, bounded-layer
continuation, EH01–EH04, and local C¹ dependence on admitted data in the ambient smooth
topology. AB63 asks for finite locally bounded K on all nonzero smooth data dominating
D(a)=[−Dq(a)[a]]₊/φ(q(a)) at admitted a.

Registered identity. (∃ ambient locally bounded K satisfying AB63) ⇔ D_T=S ⇔ F_acc=∅ at the
registered fixed context.

Proof status in the dossier. Derived on the registered inputs. The compactness lemma bounds an
already locally bounded majorant along each segment. The existence of such an independently
proved majorant, or one missing datum producing divergence, remains open.

Dossier: endpoints/subspines/EH05.md
-/

namespace AttackOnStokes.Bridges.EH05

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A : Type*) where
  admitted : Set A
  accessible : Set A
  punctured : Set A
  locallyBoundedOn : (A → ℝ) → Set A → Prop
  radialDerivative : A → ℝ
  charge : A → ℝ
  weight : ℝ → ℝ

variable {A : Type*} (ctx : Context A)

/-- A locally bounded ambient majorant excludes a first missing point. Inputs: IsCompact.image_auto. -/
def step1 : Prop :=
  (∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩ ctx.punctured, max 0
    (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a) → ctx.accessible = ∅

/-- Coverage gives a local majorant with the stated quantifiers. -/
def step2 : Prop :=
  ctx.admitted = Set.univ → ∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩
    ctx.punctured, max 0 (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a

/-- Identify the two branches. Inputs: S1, S2. -/
def step3 : Prop :=
  ((∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩ ctx.punctured, max 0
    (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a) ↔ ctx.admitted = Set.univ) ∧
    (ctx.admitted = Set.univ ↔ ctx.accessible = ∅)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step3 ctx

end

end AttackOnStokes.Bridges.EH05
