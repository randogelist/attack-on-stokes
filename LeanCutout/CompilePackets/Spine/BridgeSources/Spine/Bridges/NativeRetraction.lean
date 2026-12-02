import Spine.Bridges.M2_1
import Spine.Bridges.M2_2
import Spine.Bridges.M2_3
import Spine.M09.RegularRetraction

/-! M2.1–M2.3 instantiated at the existing datum retraction. The quotient equivalence
and the retraction remain explicit inputs. These candidate proofs concern the readout maps. -/

namespace AttackOnStokes.Bridges.NativeRetraction

variable {A Q : Type*} {D : Set A}
variable (e : Q ≃ D) (P : GGHRegularRetraction A (fun a => a ∈ D))

def readoutContext : M2_1.Context A Q where
  admitted := D
  decode := fun q => (e q).val
  equiv := e

theorem readoutConclusion : M2_1.conclusion (readoutContext e) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨q, rfl⟩
      exact (e q).property
    · intro ha
      exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
  · intro a
    exact congrArg Subtype.val (e.apply_symm_apply a)

def projectionContext : M2_2.Context A Q where
  admitted := D
  decode := fun q => (e q).val
  equiv := e
  select := fun a => e.symm (P.project a)
  project := P.project

theorem projectionConclusion : M2_2.conclusion (projectionContext e P) := by
  have readback (a : A) : (e (e.symm (P.project a))).val = (P.project a).val :=
    congrArg Subtype.val (e.apply_symm_apply (P.project a))
  refine ⟨readback, ?_, ?_⟩
  · intro a
    change (e (e.symm (P.project (e (e.symm (P.project a))).val))).val =
      (e (e.symm (P.project a))).val
    rw [readback a, readback]
    exact GGH_REGULAR_RETRACTION_IDEMPOTENT P a
  · ext a
    change ((e (e.symm (P.project a))).val = a) ↔ a ∈ D
    rw [readback]
    constructor
    · intro ha
      exact ha ▸ (P.project a).property
    · exact P.fixes a

def injectionContext : M2_3.Context A Q where
  admitted := D
  equiv := e
  select := fun a => e.symm (P.project a)

theorem injectionConclusion : M2_3.conclusion (injectionContext e P) := by
  constructor
  · intro a
    exact congrArg e.symm (Subtype.ext (P.fixes a.val a.property))
  · change Function.Injective (fun a => e.symm (P.project a)) ↔ ∀ a, a ∈ D
    constructor
    · intro h
      apply (GGH_INJECTIVITY_IFF_CLOSURE P).mp
      intro a b hab
      exact h (congrArg e.symm hab)
    · intro hall a b hab
      exact ((GGH_INJECTIVITY_IFF_CLOSURE P).mpr hall) (e.symm.injective hab)

end AttackOnStokes.Bridges.NativeRetraction
