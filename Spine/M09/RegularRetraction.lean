import Spine.M07.RegularRepresentation

/-! R08--R13: the injectivity frontier.

The raw witness readout pi remains potentially many-to-one. The
injectivity conjecture is about a fixed TOTAL datum retraction
S -> {a : S // regular a}, not about pi. S may be the smooth solenoidal
data subtype. "regular" must mean actual global unforced NSE regularity
when this abstract theorem is instantiated at the global target.

A set-theoretic retraction can be made from one regular seed. That is
not a canonical GGH construction and gives no injectivity evidence. -/

namespace AttackOnStokes
noncomputable section

/-- A total regular-output map which fixes every already regular input. -/
structure GGHRegularRetraction (S : Type*) (regular : S → Prop) where
  project : S → {a : S // regular a}
  fixes : ∀ a : S, regular a → (project a).val = a

/-- R08a: abstract existence from a seed, without testing actual
regularity or claiming a computable or continuous GGH map. -/
theorem GGH_REGULAR_RETRACTION {S : Type*} (regular : S → Prop)
    (seed : {a : S // regular a}) :
    Nonempty (GGHRegularRetraction S regular) := by
  classical
  refine ⟨⟨fun a => if h : regular a then ⟨a, h⟩ else seed, ?_⟩⟩
  intro a ha
  simp [ha]

variable {S : Type*} {regular : S → Prop}

/-- R08b: every retraction is surjective onto its regular subtype. -/
theorem GGH_REGULAR_RETRACTION_SURJ (P : GGHRegularRetraction S regular) :
    Function.Surjective P.project := by
  intro b
  exact ⟨b.val, Subtype.ext (P.fixes b.val b.property)⟩

/-- R08c: idempotence of the induced datum endomap. -/
theorem GGH_REGULAR_RETRACTION_IDEMPOTENT (P : GGHRegularRetraction S regular)
    (a : S) : (P.project (P.project a).val).val = (P.project a).val :=
  P.fixes (P.project a).val (P.project a).property

/-- R09: open conjecture for a specified native GGH retraction.
This definition alone does not assert injectivity. -/
def GGH_INJECTIVITY_CONJECTURE (P : GGHRegularRetraction S regular) : Prop :=
  Function.Injective P.project

/-- R10a: injectivity is exactly the missing full-coverage condition. -/
theorem GGH_INJECTIVITY_IFF_CLOSURE (P : GGHRegularRetraction S regular) :
    GGH_INJECTIVITY_CONJECTURE P ↔ ∀ a : S, regular a := by
  constructor
  · intro hinj a
    have hsame : P.project (P.project a).val = P.project a :=
      Subtype.ext (GGH_REGULAR_RETRACTION_IDEMPOTENT P a)
    have ha : (P.project a).val = a := hinj hsame
    exact ha ▸ (P.project a).property
  · intro hall a b hab
    have hv : (P.project a).val = (P.project b).val := congrArg Subtype.val hab
    exact (P.fixes a (hall a)).symm.trans (hv.trans (P.fixes b (hall b)))

/-- R10b: full coverage iff the ambient datum map is the identity. -/
theorem GGH_RETRACTION_ID_IFF_CLOSURE (P : GGHRegularRetraction S regular) :
    (∀ a : S, (P.project a).val = a) ↔ ∀ a : S, regular a := by
  constructor
  · intro h a
    exact h a ▸ (P.project a).property
  · intro h a
    exact P.fixes a (h a)

/-- R11: a hypothetical nonregular datum yields a concrete collision,
with its own regular image. No nonregular NSE datum is asserted. -/
theorem GGH_RETRACTION_COLLISION (P : GGHRegularRetraction S regular)
    (a : S) (ha : ¬ regular a) :
    ∃ b : S, regular b ∧ b ≠ a ∧ P.project b = P.project a := by
  refine ⟨(P.project a).val, (P.project a).property, ?_, ?_⟩
  · intro e
    exact ha (e ▸ (P.project a).property)
  · exact Subtype.ext (GGH_REGULAR_RETRACTION_IDEMPOTENT P a)

/-- R12: any surjective regular-witness readout lifts the retraction
to a witness-valued map by choice. Choice is not a native algorithm. -/
theorem GGH_RETRACTION_REPRESENTATIVE_LIFT {W : Type*}
    (P : GGHRegularRetraction S regular) (π : W → {a : S // regular a})
    (hs : Function.Surjective π) :
    ∃ select : S → W, ∀ a : S, π (select a) = P.project a := by
  exact ⟨fun a => Classical.choose (hs (P.project a)),
    fun a => Classical.choose_spec (hs (P.project a))⟩

/-- R13: the desired exact-datum smooth admission is equivalent to
injectivity of the retraction, if witness readout is surjective.
The statement does not assume or prove either open native conjecture. -/
theorem GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION {W : Type*}
    (P : GGHRegularRetraction S regular) (π : W → {a : S // regular a})
    (hs : Function.Surjective π) :
    GGH_INJECTIVITY_CONJECTURE P ↔
      ∀ a : S, ∃ w : W, (π w).val = a := by
  rw [GGH_INJECTIVITY_IFF_CLOSURE P]
  constructor
  · intro h a
    obtain ⟨w, hw⟩ := hs ⟨a, h a⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  · intro h a
    obtain ⟨w, hw⟩ := h a
    exact hw ▸ (π w).property

/-! R14--R15: the topological obstruction to a noninjective regularity
retraction. These do not assert continuity of a native retraction. -/

section RetractionTopology

variable [TopologicalSpace S] [T2Space S]

/-- Every continuous ambient retraction has a closed regular range.
This follows from the equalizer with the identity, not from NSE. -/
theorem GGH_REGULAR_RETRACTION_CLOSED
    (P : GGHRegularRetraction S regular)
    (hcont : Continuous (fun a : S => (P.project a).val)) :
    IsClosed {a : S | regular a} := by
  have he : {a : S | regular a} = {a : S | (P.project a).val = a} := by
    ext a
    change regular a ↔ (P.project a).val = a
    exact ⟨P.fixes a, fun h => h ▸ (P.project a).property⟩
  rw [he]
  exact isClosed_eq hcont continuous_id

/-- A continuous retraction onto a nonempty open subset of a connected
Hausdorff data space is the identity. Thus continuity can substitute
for injectivity, provided the actual regular set is open. -/
theorem GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY
    [PreconnectedSpace S] (P : GGHRegularRetraction S regular)
    (hopen : IsOpen {a : S | regular a}) (a₀ : S) (ha₀ : regular a₀) :
    Continuous (fun a : S => (P.project a).val) ↔
      GGH_INJECTIVITY_CONJECTURE P := by
  constructor
  · intro hcont
    have hc : IsClopen {a : S | regular a} :=
      ⟨GGH_REGULAR_RETRACTION_CLOSED P hcont, hopen⟩
    have hall : {a : S | regular a} = Set.univ :=
      hc.eq_univ ⟨a₀, ha₀⟩
    apply (GGH_INJECTIVITY_IFF_CLOSURE P).2
    intro a
    have h : a ∈ {a : S | regular a} := by
      rw [hall]
      exact Set.mem_univ _
    exact h
  · intro hinj
    have hall := (GGH_INJECTIVITY_IFF_CLOSURE P).1 hinj
    have he : (fun a : S => (P.project a).val) = id :=
      funext (fun a => P.fixes a (hall a))
    rw [he]
    exact continuous_id

end RetractionTopology

end
end AttackOnStokes
