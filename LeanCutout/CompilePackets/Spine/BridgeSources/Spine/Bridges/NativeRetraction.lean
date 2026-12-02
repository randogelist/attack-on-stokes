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

namespace AttackOnStokes.Bridges.NativeRetraction

section FixedHorizon

variable {A W : Type*} (ctx : M1_1.Context A W)

/-- The ambient inputs are smooth data; admission additionally requires the
critical-domain predicate at the same horizon as the witness readout. -/
def smoothDomain : Set ctx.smoothData := {a | a.val ∈ ctx.critical}

/-- The fixed-horizon image identity from M1.1 makes the restricted witness
readout a map to admitted smooth data, for the actual witness and datum. -/
def smoothWitnessReadout (h : M1_1.conclusion ctx) (w : {w // ctx.smoothWitness w}) :
    smoothDomain ctx := by
  have hw : ctx.readout w.val ∈ ctx.admitted :=
    h.1 ▸ (show ctx.readout w.val ∈ ctx.readout '' {v | ctx.smoothWitness v} from
      ⟨w.val, w.property, rfl⟩)
  exact ⟨⟨ctx.readout w.val, hw.2⟩, hw.1⟩

theorem smoothWitnessReadout_onto (h : M1_1.conclusion ctx) :
    Function.Surjective (smoothWitnessReadout ctx h) := by
  intro a
  have ha : a.val.val ∈ ctx.admitted := ⟨a.property, a.val.property⟩
  rw [← h.1] at ha
  obtain ⟨w, hw, he⟩ := ha
  exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext he)⟩

noncomputable def smoothQuotientEquiv (h : M1_1.conclusion ctx) :
    Quotient (GGHReadoutSetoid (smoothWitnessReadout ctx h)) ≃ smoothDomain ctx :=
  Equiv.ofBijective _ (GGH_REGULAR_REPRESENTATION_QUOTIENT _ (smoothWitnessReadout_onto ctx h))

/-- The selected retraction uses the specified fallback on outside smooth data. -/
noncomputable def seedRetraction (seed : smoothDomain ctx) :
    GGHRegularRetraction ctx.smoothData (fun a => a ∈ smoothDomain ctx) := by
  classical
  exact ⟨fun a => if ha : a ∈ smoothDomain ctx then ⟨a, ha⟩ else seed,
    fun a ha => by simp [ha]⟩

/-- M2.1 for the quotient of the actual smooth witnesses at the M1.1 horizon.
In particular its ambient readout is injective and still reads the original datum. -/
theorem smoothQuotientReadout (h : M1_1.conclusion ctx) :
    let e := smoothQuotientEquiv ctx h
    let c := readoutContext e
    M2_1.conclusion c ∧ Function.Injective c.decode ∧
      ∀ w : {w // ctx.smoothWitness w},
        (c.decode (Quotient.mk _ w)).val = ctx.readout w.val := by
  dsimp only
  exact ⟨readoutConclusion _, Subtype.val_injective.comp (smoothQuotientEquiv ctx h).injective,
    fun _ => rfl⟩

/-- M2.2 for the same quotient and specified seed. In addition to
idempotence and the fixed set, every excluded input reads back as the seed. -/
theorem smoothQuotientProjection (h : M1_1.conclusion ctx) (seed : smoothDomain ctx) :
    let c := projectionContext (smoothQuotientEquiv ctx h) (seedRetraction ctx seed)
    M2_2.conclusion c ∧ M2_2.step2 c ∧
      ∀ a, a ∉ smoothDomain ctx → c.decode (c.select a) = seed.val := by
  classical
  let c := projectionContext (smoothQuotientEquiv ctx h) (seedRetraction ctx seed)
  have hc : M2_2.conclusion c := projectionConclusion _ _
  refine ⟨hc, fun a => ⟨hc.2.1 a, ?_⟩, ?_⟩
  · exact Set.ext_iff.mp hc.2.2 a
  · intro a ha
    change c.decode (c.select a) = _
    rw [hc.1]
    simp [c, projectionContext, seedRetraction, ha]

/-- M2.3 gives the bijection on admitted data, the full-coverage equivalence,
and the actual seed collision for each excluded smooth input. -/
theorem smoothQuotientInjection (h : M1_1.conclusion ctx) (seed : smoothDomain ctx) :
    let c := injectionContext (smoothQuotientEquiv ctx h) (seedRetraction ctx seed)
    M2_3.conclusion c ∧ M2_3.step1 c ∧
      ∀ a, a ∉ smoothDomain ctx → seed.val ≠ a ∧ c.select seed.val = c.select a := by
  classical
  let c := injectionContext (smoothQuotientEquiv ctx h) (seedRetraction ctx seed)
  have hc : M2_3.conclusion c := injectionConclusion _ _
  have restriction : (fun a : c.admitted => c.select a.val) = c.equiv.symm := funext hc.1
  refine ⟨hc, ⟨hc.1, restriction ▸ c.equiv.symm.bijective⟩, ?_⟩
  intro a ha
  refine ⟨fun he => ha (he ▸ seed.property), ?_⟩
  change c.select seed.val = c.select a
  rw [hc.1 seed]
  simp [c, injectionContext, seedRetraction, ha]
  rfl

end FixedHorizon

end AttackOnStokes.Bridges.NativeRetraction
