import SCBConservation.Unconditional.Statement
import SCBConservation.Unconditional.Spine.Completeness
import SCBConservation.Unconditional.Spine.Fragment
import SCBConservation.Unconditional.Spine.Inner

/-!
The endpoint Statement is unchanged. The theorem of_finite_inner isolates
a sufficient model construction. There is no assumption of consistency
or of an externally well-founded universe. The name main is reserved
for a future proof with no parameter.
-/

set_option autoImplicit false
namespace SCBConservation.Unconditional

theorem introduce_CH {p : F} (h : Proves ZFC p) : Proves ZFC_CH p :=
  h.extendBy CH

/-- Only countable base models and the actual finite list used by the
proof need be considered. The inner copy must contain the internal HF
object of the ambient model. None of the input formulas φ occur here. -/
def FiniteInnerCH : Prop :=
  ∀ (M : World), Countable M.carrier → Models M ZFC →
    ∀ u : M.carrier, LeastAdj M u →
    ∀ l : List F, (∀ a ∈ l, ZFC_CH a) →
      ∃ (N : World) (e : Initial N M) (v : N.carrier),
        e.map v = u ∧ Models N (fragment l)

/-- This formulation allows an implementation from a full inner model. -/
def InnerCH : Prop :=
  ∀ (M : World), Countable M.carrier → Models M ZFC →
    ∃ (N : World) (e : Initial N M), Models N ZFC ∧ Holds N CH ∧
      ∀ u : M.carrier, LeastAdj M u → ∃ v, e.map v = u

theorem finite_of_inner (h : InnerCH) : FiniteInnerCH := by
  intro M hcnt hm u hu l hl
  obtain ⟨N, e, hn, hCH, hHF⟩ := h M hcnt hm
  obtain ⟨v, hv⟩ := hHF u hu
  exact ⟨N, e, v, hv, fun a ha => (models_extend hn hCH) a (hl a ha)⟩

theorem of_finite_inner (h : FiniteInnerCH) : Statement := by
  intro φ hc
  change Proves ZFC_CH (HF.sentence φ) ↔ Proves ZFC (HF.sentence φ)
  refine ⟨?_, introduce_CH⟩
  intro hp
  obtain ⟨l, hl, hproof⟩ := finite_support hp
  apply countable_complete
  intro M hcnt hm ρ u
  let τ : Env M := Function.update ρ 0 u
  change eval M HF.atZero τ → eval M (HF.inside φ) τ
  intro hτ
  obtain ⟨N, e, v, hv, hn⟩ := h M hcnt hm (τ 0) ((least_iff M τ).mp hτ) l hl
  exact e.reflect_at hc v τ hv hτ (hproof.sound N hn)

theorem of_inner (h : InnerCH) : Statement :=
  of_finite_inner (finite_of_inner h)

/-- The substructure on a nonempty class P, with the original relation. -/
def restrictWorld (M : World) (P : M.carrier → Prop) (u : M.carrier)
    (hu : P u) : World where
  carrier := {x : M.carrier // P x}
  point := ⟨u, hu⟩
  rel a b := M.rel a.val b.val

def Downward (M : World) (P : M.carrier → Prop) : Prop :=
  ∀ x y, M.rel x y → P y → P x

def restrictionMap {M : World} {P : M.carrier → Prop} {u : M.carrier}
    (hu : P u) (hd : Downward M P) : Initial (restrictWorld M P u hu) M where
  map := fun x => Subtype.val x
  inj := fun _ _ he => Subtype.ext he
  mem := fun _ _ => Iff.rfl
  down := by
    intro a b hab
    exact ⟨⟨a, hd a (Subtype.val b) hab (Subtype.property b)⟩, rfl⟩

/-- It suffices to handle a countable base model failing CH. Choose its
internal constructible class, containing its internal HF set. A model
built solely from the external well-founded sets does not suffice. -/
def ConstructibleCase : Prop :=
  ∀ M : World, Countable M.carrier → Models M ZFC → ¬ Holds M CH →
    ∀ u : M.carrier, LeastAdj M u →
      ∃ (P : M.carrier → Prop) (hu : P u), Downward M P ∧
        Models (restrictWorld M P u hu) ZFC_CH

theorem of_constructible_case (h : ConstructibleCase) : Statement := by
  classical
  intro φ hc
  change Proves ZFC_CH (HF.sentence φ) ↔ Proves ZFC (HF.sentence φ)
  refine ⟨?_, introduce_CH⟩
  intro hp
  apply countable_complete
  intro M hcnt hm
  by_cases hch : Holds M CH
  · exact hp.sound M (models_extend hm hch)
  intro ρ u
  let τ : Env M := Function.update ρ 0 u
  change eval M HF.atZero τ → eval M (HF.inside φ) τ
  intro hτ
  obtain ⟨P, hu, hd, hn⟩ := h M hcnt hm hch (τ 0) ((least_iff M τ).mp hτ)
  let N := restrictWorld M P (τ 0) hu
  let e : Initial N M := restrictionMap (M := M) (P := P) hu hd
  exact e.reflect_at hc N.point τ rfl hτ (hp.sound N hn)

/-- The original model interface can still be used. Completeness is
derived in this package, so it is absent from the theorem parameters. -/
theorem of_ch_cover (h : CoverFor CH) : Statement := by
  intro φ hc
  let R : Representation (HF.sentence φ) :=
    { closed := HF.sentence_closed hc
      arithmetic := φ
      noParams := hc
      identifies := fun M _ ρ => (eval_bi M ρ _ _).mpr Iff.rfl }
  exact R.remove base_completeness h

theorem of_constructible (h : ConstructibleCore) : Statement :=
  of_ch_cover h.forCH

/-- The arithmetic test presentation is an instance of the exact target. -/
theorem for_test (h : Statement) (D : Test) :
    Proves ZFC_CH D.statement ↔ Proves ZFC D.statement :=
  h D.body D.closed

end SCBConservation.Unconditional

#print axioms SCBConservation.Unconditional.base_completeness
#print axioms SCBConservation.Unconditional.of_finite_inner
#print axioms SCBConservation.Unconditional.of_constructible_case
#print axioms SCBConservation.Unconditional.of_ch_cover
