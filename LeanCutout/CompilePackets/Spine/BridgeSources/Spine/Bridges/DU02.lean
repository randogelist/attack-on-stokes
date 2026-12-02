import Spine.Bridges.DU01
import Spine.Bridges.M2_3

/-! # DU02 · GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE

Scope. Fix a horizon, its native open admitted set D with small-data core, and a total datum
retraction P:S→D fixing D. If phrasing coverage as exact witness readout, assume readout W→D is
onto.

Registered identity. D_T=S ⇔ F_acc=∅ ⇔ Injective(Γ_T:S→W/∼); with onto decoding this also gives
exact-datum coverage.

Proof status in the dossier. Derived on the registered inputs. The native total retraction,
quotient equivalence and exact decoder are hypotheses. An orthogonal retraction onto a closed
linear subspace would not establish a retraction onto nonlinear admission.

Dossier: endpoints/subspines/DU02.md
-/

namespace AttackOnStokes.Bridges.DU02

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A Q : Type*) where
  admitted : Set A
  accessible : Set A
  select : A → Q
  decode : Q → admitted

variable {A Q : Type*} (ctx : Context A Q)

/-- At a fixed context, D_T=S exactly when F_acc is empty. Inputs: IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ctx.admitted = Set.univ ↔ ctx.accessible = ∅

/-- Ambient injectivity of Γ_T is equivalent to coverage. -/
def step2 : Prop :=
  Function.Injective ctx.select ↔ ctx.admitted = Set.univ

/-- Exact-datum readout detects the same coverage where the decoder is onto the admitted subtype. -/
def step3 : Prop :=
  Function.Surjective ctx.decode → ((∀ a, ∃ q, (ctx.decode q).val = a) ↔ ctx.admitted = Set.univ)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.DU02
