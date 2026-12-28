import RoyalCourtContinuum.Spine.Bounds
import RoyalCourtContinuum.Spine.Support
import RoyalCourtContinuum.Projection.Spine.Arithmetic

/-! A fixed source ultrafilter simultaneously projects onto all target ultrafilters.
The source is chosen before the target. The map can depend on the target. -/
set_option autoImplicit false
namespace RoyalCourtContinuum.Projection
noncomputable section
open scoped Cardinal
universe u

variable {α β : Type u}

def UniversalOn (α : Type u) (V : Ultrafilter β) : Prop :=
  ∀ U : Ultrafilter α, ∃ f : β → α, V.map f = U

def UniversalProjection (α β : Type u) : Prop :=
  ∃ V : Ultrafilter β, UniversalOn α V

/-- An inclusion followed by a retraction recovers literal equality of ultrafilters. -/
theorem universalOn_iff [Infinite α] (e : α ↪ β) (V : Ultrafilter β) :
    UniversalOn α V ↔ ∀ x : Court α, coordinateEmbedding e x ≤ cls V := by
  constructor
  · intro h x
    obtain ⟨U,rfl⟩ := has_rep x
    obtain ⟨f,hf⟩ := h U
    rw [coordinateEmbedding_cls, cls_le]
    exact ⟨e ∘ f, by rw [← Ultrafilter.map_map, hf]⟩
  · intro h U
    have hu := h (cls U)
    rw [coordinateEmbedding_cls, cls_le] at hu
    obtain ⟨g,hg⟩ := hu
    let r : β → α := Function.invFun e
    have er : r ∘ e = id := funext (Function.leftInverse_invFun e.injective)
    refine ⟨r ∘ g, ?_⟩
    rw [← Ultrafilter.map_map, hg, Ultrafilter.map_map, er, Ultrafilter.map_id]

theorem universal_iff_bounded [Infinite α] (e : α ↪ β) :
    UniversalProjection α β ↔ BddAbove (Set.range (coordinateEmbedding e)) := by
  constructor
  · rintro ⟨V,hV⟩
    refine ⟨cls V, ?_⟩
    rintro y ⟨x,rfl⟩
    exact (universalOn_iff e V).mp hV x
  · rintro ⟨y,hy⟩
    refine ⟨rep y, (universalOn_iff e (rep y)).mpr ?_⟩
    intro x
    rw [cls_rep]
    exact hy ⟨x,rfl⟩

/-- The sharp threshold, without assuming that either cardinal is regular. -/
theorem universal_iff_size [Infinite α] [Infinite β] (e : α ↪ β) :
    UniversalProjection α β ↔
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) ≤ (2 : Cardinal.{u}) ^ #β := by
  rw [universal_iff_bounded e, ROYAL_COURT_BOUNDED_IFF,
    Cardinal.mk_range_eq _ (coordinateEmbedding e).injective, ROYAL_COURT_CARDINALITY]

theorem universal_iff_step [Infinite α] [Infinite β] (hs : #β = Order.succ (#α)) :
    UniversalProjection α β ↔ Step (#α) := by
  obtain ⟨e⟩ := (Cardinal.le_def α β).mp ((Order.lt_succ (#α)).le.trans_eq hs.symm)
  unfold Step
  rw [universal_iff_size e, hs]

theorem universal_at_iff_step (κ : Cardinal.{u}) (hk : Cardinal.aleph0 ≤ κ) :
    UniversalProjection κ.out (Order.succ κ).out ↔ Step κ := by
  letI : Infinite κ.out := Cardinal.infinite_iff.mpr (by rw [Cardinal.mk_out]; exact hk)
  letI : Infinite (Order.succ κ).out :=
    Cardinal.infinite_iff.mpr (by rw [Cardinal.mk_out]; exact hk.trans (Order.lt_succ κ).le)
  have he : #((Order.succ κ).out) = Order.succ (#κ.out) := by
    rw [Cardinal.mk_out, Cardinal.mk_out]
  exact (universal_iff_step he).trans (iff_of_eq (congrArg Step (Cardinal.mk_out κ)))

/-- Every large set in a universal source is strictly larger than the target carrier. -/
theorem support_gt [Infinite α] (e : α ↪ β) {V : Ultrafilter β}
    (h : UniversalOn α V) {S : Set β} (hs : S ∈ V) : #α < #S := by
  by_contra hn
  have sm : #S ≤ #α := le_of_not_gt hn
  have he : cls (rep (cls V)) ≤ cls V := (cls_rep (cls V)).le
  obtain ⟨f,hf⟩ := cls_le.mp he
  have hr : cls V ∈ Set.range (coordinateEmbedding e) := by
    apply (coordinateEmbedding_range e (cls V)).mpr
    refine ⟨f '' S, ?_, Cardinal.mk_image_le.trans sm⟩
    rw [← hf]
    change f '' S ∈ Filter.map f (V : Filter β)
    exact Filter.image_mem_map hs
  obtain ⟨x,hx⟩ := hr
  have hb : BddAbove (Set.univ : Set (Court α)) := by
    refine ⟨x,?_⟩
    intro y _
    apply (coordinateEmbedding e).le_iff_le.mp
    exact ((universalOn_iff e V).mp h y).trans_eq hx.symm
  have bad := (ROYAL_COURT_BOUNDED_IFF _).mp hb
  rw [Cardinal.mk_univ, ROYAL_COURT_CARDINALITY] at bad
  exact (not_le_of_gt (Cardinal.cantor _)) bad

theorem uniform_at_successor [Infinite α] (hs : #β = Order.succ (#α))
    {V : Ultrafilter β} (h : UniversalOn α V) {S : Set β} (hS : S ∈ V) : #S = #β := by
  obtain ⟨e⟩ := (Cardinal.le_def α β).mp ((Order.lt_succ (#α)).le.trans_eq hs.symm)
  exact le_antisymm (Cardinal.mk_set_le S)
    (hs.trans_le (Order.succ_le_iff.mpr (support_gt e h hS)))

/-- If one witness exists, there are witnesses strictly above every small family. -/
theorem universal_above [Infinite α] [Infinite β] (e : α ↪ β)
    (h : UniversalProjection α β) (B : Set (Court β))
    (hB : #B ≤ (2 : Cardinal.{u}) ^ #β) :
    ∃ V : Ultrafilter β, UniversalOn α V ∧ ∀ x ∈ B, x < cls V := by
  let C := Set.range (coordinateEmbedding e)
  have hc : #C ≤ (2 : Cardinal.{u}) ^ #β :=
    (ROYAL_COURT_BOUNDED_IFF C).mp ((universal_iff_bounded e).mp h)
  have hi : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ #β :=
    (Cardinal.aleph0_le_mk β).trans (Cardinal.cantor _).le
  have hu : #(B ∪ C : Set (Court β)) ≤ (2 : Cardinal.{u}) ^ #β :=
    (Cardinal.mk_union_le B C).trans
      ((add_le_add hB hc).trans_eq (Cardinal.add_eq_self hi))
  obtain ⟨y,hy⟩ := strict_upper (B ∪ C) hu
  refine ⟨rep y,(universalOn_iff e (rep y)).mpr ?_,?_⟩
  · intro x
    rw [cls_rep]
    exact (hy _ (Set.mem_union_right B (show coordinateEmbedding e x ∈ C from ⟨x,rfl⟩))).le
  · intro x hx
    rw [cls_rep]
    exact hy x (Set.mem_union_left C hx)

end
end RoyalCourtContinuum.Projection
