import RoyalCourtWOB.Spine.TransferObjects

/-!
BX12. Compare the r7 hierarchy with a second class of ZF sets.
The candidate class is a parameter. Instantiating it as L(ℝ) requires
its minimality, its internal stage recursion and the absoluteness of the
particular interpretation of the extra predicates. No hypothesis identifies
the two classes or their stages in advance.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified

set_option autoImplicit false
noncomputable section

/-- An external certificate of height. The minimality assumptions below
are stated with this certificate, without presupposing a formal development
of the internal ordinal operation on ZFSet. -/
def FullHeight (M : Z → Prop) : Prop :=
  ∃ f : StageOrd → Z, (∀ a, M (f a)) ∧ ∀ a b, a < b → f a ∈ f b

theorem BX12_level_mem (E : Atoms) {a b : StageOrd} (hab : a < b) :
    level E a ∈ level E b := by
  have he : slice E (level E a) (.eq 0 0) [] = level E a := by
    apply ZFSet.ext
    intro x
    rw [slice, ZFSet.mem_sep]
    exact ⟨And.left,fun hx => ⟨hx,rfl⟩⟩
  have h := slice_mem (E := E) (s := level E a) (.eq 0 0)
    (e := []) (by simp [Inside])
  rw [he] at h
  exact mem_level.mpr (Or.inr ⟨a,hab,h⟩)

theorem BX12_height (E : Atoms) : FullHeight (model E) :=
  ⟨level E,stage_inside E,fun _ _ h => BX12_level_mem E h⟩

/-- The recursion equation is required only on elements of N.
Closure under individual slices is used to get the unrestricted equation. -/
structure HierarchyComparison (E : Atoms) (N : Z → Prop) where
  transit : ∀ s, N s → ∀ x ∈ s, N x
  hasReals : N reals
  localAtoms : Atoms
  agree : ∀ k e, Inside N e → (E k e ↔ localAtoms k e)
  stages : StageOrd → Z
  internal : ∀ o, N (stages o)
  rule : ∀ o x, N x → (x ∈ stages o ↔
    x ∈ reals ∨ ∃ a < o, x ∈ nextSet localAtoms (stages a))
  slice_closed : ∀ s, N s → ∀ p e, Inside (domain s) e → N (slice localAtoms s p e)
  minimal : ∀ (A : Atoms) (M : Z → Prop), ZFLaws A M → M reals →
    FullHeight M → ∀ x, N x → M x

variable {E : Atoms} {N : Z → Prop}

namespace HierarchyComparison

variable (d : HierarchyComparison E N)

theorem sat_agree {s : Z} (hs : N s) (p : Form) {e : List Z}
    (he : Inside (domain s) e) :
    Sat E (domain s) p e ↔ Sat d.localAtoms (domain s) p e := by
  induction p generalizing e with
  | eq => exact Iff.rfl
  | mem => exact Iff.rfl
  | extra k => exact d.agree k e (he.weaken (d.transit s hs))
  | neg p ih => exact not_congr (ih he)
  | both p q ih iq => exact and_congr (ih he) (iq he)
  | flipTwo p ih => exact ih he.interchange_mem
  | omitSecond p ih => exact ih he.remove_mem
  | same p q ih iq => exact iff_congr (ih he) (iq he)
  | ex p ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(ih (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mp h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(ih (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mpr h⟩

theorem slice_eq {s : Z} (hs : N s) (p : Form) {e : List Z}
    (he : Inside (domain s) e) :
    slice E s p e = slice d.localAtoms s p e := by
  apply ZFSet.ext
  intro x
  simp only [slice,ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,(d.sat_agree hs p (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mp h⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,(d.sat_agree hs p (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mpr h⟩

theorem next_eq {s : Z} (hs : N s) : nextSet E s = nextSet d.localAtoms s := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨p,e,he,rfl⟩ := (ZFSet.mem_sep.mp hx).2
    rw [d.slice_eq hs p he]
    exact slice_mem p he
  · intro hx
    obtain ⟨p,e,he,rfl⟩ := (ZFSet.mem_sep.mp hx).2
    rw [← d.slice_eq hs p he]
    exact slice_mem p he

theorem next_internal {s x : Z} (hs : N s) (hx : x ∈ nextSet d.localAtoms s) : N x := by
  obtain ⟨p,e,he,rfl⟩ := (ZFSet.mem_sep.mp hx).2
  exact d.slice_closed s hs p e he

theorem stage_eq (o : StageOrd) : level E o = d.stages o := by
  refine Ordinal.lt_wf.induction (C := fun b : StageOrd => level E b = d.stages b) o ?_
  intro b ih
  apply ZFSet.ext
  intro x
  rw [mem_level]
  constructor
  · rintro (hr | ⟨a,ha,hx⟩)
    · exact (d.rule b x (d.transit reals d.hasReals x hr)).mpr (Or.inl hr)
    · rw [ih a ha,d.next_eq (d.internal a)] at hx
      exact (d.rule b x (d.next_internal (d.internal a) hx)).mpr (Or.inr ⟨a,ha,hx⟩)
  · intro hx
    rcases (d.rule b x (d.transit _ (d.internal b) x hx)).mp hx with hr | ⟨a,ha,h⟩
    · exact Or.inl hr
    · refine Or.inr ⟨a,ha,?_⟩
      rw [ih a ha,d.next_eq (d.internal a)]
      exact h

end HierarchyComparison

theorem BX12_identify (d : HierarchyComparison E N) : model E = N := by
  funext x
  apply propext
  constructor
  · rintro ⟨o,ho⟩
    rw [d.stage_eq o] at ho
    exact d.transit _ (d.internal o) x ho
  · exact d.minimal E (model E) (model_laws E) (all_reals_in_model E) (BX12_height E) x

theorem BX12_transfer (d : HierarchyComparison E N)
    (h : ZFLaws E (model E) ∧ ObjectWob (model E) ∧ ¬ ObjectBPI (model E)) :
    ZFLaws E N ∧ ObjectWob N ∧ ¬ ObjectBPI N := by
  rw [← BX12_identify d]
  exact h

theorem BX12_obstruction (d : HierarchyComparison E N) {F : Z}
    (h : Obstruction (model E) F) : Obstruction N F := by
  rw [← BX12_identify d]
  exact h

end
end RoyalCourtWOB.ProductModel
