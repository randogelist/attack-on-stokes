import RoyalCourtContinuum.Spine.Realization

/-! The exact size of a lower cone, the total number of classes and
the boundedness criterion all use the same family of coordinate maps. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal
universe u

variable {α : Type u} [Infinite α]

theorem self_maps (α : Type u) [Infinite α] : #(α → α) = (2 : Cardinal.{u}) ^ #α := by
  rw [← Cardinal.power_def, Cardinal.power_self_eq (Cardinal.aleph0_le_mk α)]

theorem cone_bound (x : Court α) : #(Set.Iic x) ≤ (2 : Cardinal.{u}) ^ #α := by
  let f (g : α → α) := cls ((rep x).map g)
  have sub : Set.Iic x ⊆ Set.range f := by
    intro b hb
    obtain ⟨g,hg⟩ := rep_le.mp (show b ≤ x from hb)
    exact ⟨g,(congrArg cls hg).trans (cls_rep b)⟩
  exact (Cardinal.mk_le_mk_of_subset sub).trans
    (Cardinal.mk_range_le.trans_eq (self_maps α))

/-- If D is cofinal, pairs of an index and a self-map cover ALL ultrafilters,
including the different representatives of a single orbit. -/
theorem cofinal_lower {ι : Type u} (D : ι → Court α)
    (h : ∀ x, ∃ i, x ≤ D i) : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) ≤ #ι := by
  let eval (p : ι × (α → α)) := (rep (D p.1)).map p.2
  have he : Function.Surjective eval := by
    intro U
    obtain ⟨i,hi⟩ := h (cls U)
    have hle : cls U ≤ cls (rep (D i)) := by rwa [cls_rep]
    obtain ⟨f,hf⟩ := cls_le.mp hle
    exact ⟨(i,f),hf⟩
  have hcard := Cardinal.mk_le_of_surjective he
  rw [point_card, ← Cardinal.mul_def, self_maps] at hcard
  let m := max #ι ((2 : Cardinal.{u}) ^ #α)
  have hinf : Cardinal.aleph0 ≤ m :=
    ((Cardinal.aleph0_le_mk α).trans (Cardinal.cantor _).le).trans (le_max_right _ _)
  have hm : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) ≤ m :=
    hcard.trans (Cardinal.mul_le_of_le hinf (le_max_left _ _) (le_max_right _ _))
  by_contra hn
  exact (not_le_of_gt (max_lt (lt_of_not_ge hn) (Cardinal.cantor ((2 : Cardinal.{u}) ^ #α)))) hm

theorem ROYAL_COURT_CARDINALITY (α : Type u) [Infinite α] :
    #(Court α) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) := by
  have hir : Function.Injective (rep : Court α → Ultrafilter α) := by
    intro x y he
    exact (cls_rep x).symm.trans ((congrArg cls he).trans (cls_rep y))
  exact le_antisymm ((Cardinal.mk_le_of_injective hir).trans_eq (point_card α))
    (cofinal_lower (id : Court α → Court α) (fun x => ⟨x,le_rfl⟩))

theorem ROYAL_COURT_COFINALITY (α : Type u) [Infinite α] :
    Order.cof (Court α) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) := by
  obtain ⟨s,hs,he⟩ := Order.exists_cof_eq (Court α)
  apply le_antisymm ((Order.cof_le_cardinalMk _).trans_eq (ROYAL_COURT_CARDINALITY α))
  rw [← he]
  apply cofinal_lower (fun i : ↥s => i.val)
  intro x
  obtain ⟨y,hy,hxy⟩ := hs x
  exact ⟨⟨y,hy⟩,hxy⟩

/-- Boundedness has a sharp cardinal threshold for every infinite carrier. -/
theorem ROYAL_COURT_BOUNDED_IFF (B : Set (Court α)) :
    BddAbove B ↔ #B ≤ (2 : Cardinal.{u}) ^ #α := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    have h : B ⊆ Set.Iic x := fun _ hb => hx hb
    exact (Cardinal.mk_le_mk_of_subset h).trans (cone_bound x)
  · intro hb
    obtain ⟨e⟩ := (Cardinal.le_def ↥B (Set α)).mp (hb.trans_eq Cardinal.mk_set.symm)
    obtain ⟨a⟩ := Infinite.nonempty α
    let D : Set α → Ultrafilter α :=
      Function.extend e (fun b : ↥B => rep b.val) (fun _ => pure a)
    obtain ⟨f,hf⟩ := ROYAL_COURT_SIMULTANEOUS_PROJECTIONS α
    obtain ⟨U,hU⟩ := hf D
    refine ⟨cls U,?_⟩
    intro x hx
    let b : ↥B := ⟨x,hx⟩
    have hd : D (e b) = rep x :=
      e.injective.extend_apply (fun y : ↥B => rep y.val) (fun _ => pure a) b
    have hle : cls (rep x) ≤ cls U := cls_le.mpr ⟨f (e b),(hU (e b)).trans hd⟩
    exact (cls_rep x).symm.le.trans hle

theorem strict_upper (B : Set (Court α)) (hB : #B ≤ (2 : Cardinal.{u}) ^ #α) :
    ∃ x : Court α, ∀ b ∈ B, b < x := by
  have ha : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ #α :=
    (Cardinal.aleph0_le_mk α).trans (Cardinal.cantor _).le
  have missing : ∃ y : Court α, ¬ ∃ i : ↥B, y ≤ i.val := by
    by_contra hn
    have hc : ∀ y : Court α, ∃ i : ↥B, y ≤ i.val :=
      fun y => Classical.byContradiction fun hy => hn ⟨y,hy⟩
    have ht := cofinal_lower (fun i : ↥B => i.val) hc
    exact (not_le_of_gt (Cardinal.cantor _)) (ht.trans hB)
  obtain ⟨y,hy⟩ := missing
  have hyc : #({y} : Set (Court α)) ≤ (2 : Cardinal.{u}) ^ #α := Cardinal.mk_le_aleph0.trans ha
  have hb : #(B ∪ {y} : Set (Court α)) ≤ (2 : Cardinal.{u}) ^ #α :=
    (Cardinal.mk_union_le B {y}).trans
      ((add_le_add hB hyc).trans_eq (Cardinal.add_eq_self ha))
  obtain ⟨z,hz⟩ := (ROYAL_COURT_BOUNDED_IFF _).mpr hb
  have hzy : y ≤ z := hz (Set.mem_union_right _ (Set.mem_singleton y))
  refine ⟨z,?_⟩
  intro b h
  exact lt_of_le_not_ge (hz (Set.mem_union_left _ h))
    (fun hzb => hy ⟨⟨b,h⟩,hzy.trans hzb⟩)

end
end RoyalCourtContinuum
