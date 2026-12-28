import RoyalCourtContinuum.Spine.Court

/-! Extension along injections of coordinate sets. The image is determined
by the size of a large set and is closed under passing to lower classes. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal

universe u

variable {α β γ : Type u}

/-- The coordinates on the two sides can be embedded independently. -/
theorem coordinate_map_le_iff [Infinite α] (e d : α ↪ β) (U V : Ultrafilter α) :
    cls (U.map e) ≤ cls (V.map d) ↔ cls U ≤ cls V := by
  rw [cls_le, cls_le]
  constructor
  · rintro ⟨f, hf⟩
    let r : β → α := Function.invFun e
    have he : r ∘ e = id := funext (Function.leftInverse_invFun e.injective)
    have h := congrArg (fun M : Ultrafilter β => M.map r) hf
    change ((V.map d).map f).map r = (U.map e).map r at h
    simp only [Ultrafilter.map_map, he, Ultrafilter.map_id] at h
    exact ⟨_, h⟩
  · rintro ⟨f, hf⟩
    let r : β → α := Function.invFun d
    have hd (a : α) : r (d a) = a := Function.leftInverse_invFun d.injective a
    have he : ((e ∘ f) ∘ r) ∘ d = e ∘ f := by
      funext a
      change e (f (r (d a))) = e (f a)
      rw [hd]
    refine ⟨(e ∘ f) ∘ r, ?_⟩
    rw [Ultrafilter.map_map, he, ← Ultrafilter.map_map, hf]

/-- View the Court on α inside the Court on β. -/
def coordinateEmbedding [Infinite α] (e : α ↪ β) : Court α ↪o Court β :=
  OrderEmbedding.ofMapLEIff (fun x : Court α => cls ((rep x).map e)) (by
    intro x y
    change cls ((rep x).map e) ≤ cls ((rep y).map e) ↔ x ≤ y
    rw [coordinate_map_le_iff, cls_rep, cls_rep])

theorem coordinateEmbedding_cls [Infinite α] (e : α ↪ β) (U : Ultrafilter α) :
    coordinateEmbedding e (cls U) = cls (U.map e) := by
  change cls ((rep (cls U)).map e) = cls (U.map e)
  apply le_antisymm
  · exact (coordinate_map_le_iff e e (rep (cls U)) U).mpr (cls_rep (cls U)).le
  · exact (coordinate_map_le_iff e e U (rep (cls U))).mpr (cls_rep (cls U)).ge

theorem coordinateEmbedding_independent [Infinite α] (e d : α ↪ β) (x : Court α) :
    coordinateEmbedding e x = coordinateEmbedding d x := by
  change cls ((rep x).map e) = cls ((rep x).map d)
  exact le_antisymm ((coordinate_map_le_iff e d (rep x) (rep x)).mpr le_rfl)
    ((coordinate_map_le_iff d e (rep x) (rep x)).mpr le_rfl)

theorem coordinateEmbedding_trans [Infinite α] [Infinite β] (e : α ↪ β) (d : β ↪ γ)
    (x : Court α) :
    coordinateEmbedding d (coordinateEmbedding e x) = coordinateEmbedding (e.trans d) x := by
  change coordinateEmbedding d (cls ((rep x).map e)) = cls ((rep x).map (d ∘ e))
  rw [coordinateEmbedding_cls, Ultrafilter.map_map]

/-- Encode a large subset of β by coordinates in α and decode on its image. -/
private theorem compress_support [Infinite α] (e : α ↪ β) (U : Ultrafilter β)
    {S : Set β} (hs : S ∈ U) (j : ↥S ↪ α) :
    ∃ V : Ultrafilter α, cls (V.map e) = cls U := by
  obtain ⟨z⟩ := Infinite.nonempty α
  let val : ↥S → β := fun a => a.val
  have hval : Function.Injective val := fun _ _ h => Subtype.ext h
  let f : β → α := Function.extend val j (fun _ => z)
  let t : ↥S → β := e ∘ j
  have ht : Function.Injective t := e.injective.comp j.injective
  let g : β → β := Function.extend t val id
  have hgf : Filter.EventuallyEq (U : Filter β) (g ∘ (e ∘ f)) id := by
    change {b : β | g (e (f b)) = b} ∈ (U : Filter β)
    apply Filter.mem_of_superset (show S ∈ (U : Filter β) from hs)
    intro b hb
    have hf : f b = j ⟨b,hb⟩ := hval.extend_apply j (fun _ => z) ⟨b,hb⟩
    change g (e (f b)) = b
    rw [hf]
    exact ht.extend_apply val id ⟨b,hb⟩
  refine ⟨U.map f, ?_⟩
  rw [Ultrafilter.map_map]
  apply le_antisymm
  · exact cls_le.mpr ⟨e ∘ f, rfl⟩
  · apply cls_le.mpr
    refine ⟨g, ?_⟩
    rw [Ultrafilter.map_map]
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map]
    exact (Filter.map_congr hgf).trans Filter.map_id

/-- A class lies in the copy on α iff its representative concentrates on a
set of size at most #α. The set may be anywhere in β. -/
theorem coordinateEmbedding_range [Infinite α] (e : α ↪ β) (x : Court β) :
    x ∈ Set.range (coordinateEmbedding e) ↔ ∃ S : Set β, S ∈ rep x ∧ #S ≤ #α := by
  constructor
  · rintro ⟨y, rfl⟩
    have hm : cls (rep (coordinateEmbedding e y)) ≤ cls ((rep y).map e) :=
      (cls_rep (coordinateEmbedding e y)).le
    obtain ⟨f, hf⟩ := cls_le.mp hm
    rw [Ultrafilter.map_map] at hf
    refine ⟨Set.range (f ∘ e), ?_, Cardinal.mk_range_le⟩
    rw [← hf]
    change Set.range (f ∘ e) ∈ Filter.map (f ∘ e) (rep y : Filter α)
    exact Filter.range_mem_map
  · rintro ⟨S, hs, hcard⟩
    obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hcard
    obtain ⟨V, hV⟩ := compress_support e (rep x) hs j
    exact ⟨cls V, (coordinateEmbedding_cls e V).trans (hV.trans (cls_rep x))⟩

theorem coordinateEmbedding_lower [Infinite α] (e : α ↪ β) {x y : Court β}
    (hxy : x ≤ y) (hy : y ∈ Set.range (coordinateEmbedding e)) :
    x ∈ Set.range (coordinateEmbedding e) := by
  obtain ⟨S, hs, hcard⟩ := (coordinateEmbedding_range e y).mp hy
  obtain ⟨f, hf⟩ := rep_le.mp hxy
  apply (coordinateEmbedding_range e x).mpr
  refine ⟨f '' S, ?_, Cardinal.mk_image_le.trans hcard⟩
  rw [← hf]
  change f '' S ∈ Filter.map f (rep y : Filter β)
  exact Filter.image_mem_map hs

/-- Computing a lower cone in the larger Court adds no new elements. -/
theorem coordinateEmbedding_cone [Infinite α] (e : α ↪ β) (x : Court α) :
    #(Set.Iic (coordinateEmbedding e x)) = #(Set.Iic x) := by
  let f : Set.Iic x → Set.Iic (coordinateEmbedding e x) :=
    fun y => ⟨coordinateEmbedding e y.val, (coordinateEmbedding e).monotone y.property⟩
  have hi : Function.Injective f := by
    intro y z h
    have hh : coordinateEmbedding e y.val = coordinateEmbedding e z.val :=
      congrArg Subtype.val h
    exact Subtype.ext ((coordinateEmbedding e).injective hh)
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    have hr : y ∈ Set.range (coordinateEmbedding e) :=
      coordinateEmbedding_lower e (show y ≤ coordinateEmbedding e x from hy) ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := hr
    have hzx : z ≤ x := (coordinateEmbedding e).le_iff_le.mp
      (hz.le.trans (show y ≤ coordinateEmbedding e x from hy))
    exact ⟨⟨z,hzx⟩,Subtype.ext hz⟩
  exact le_antisymm (Cardinal.mk_le_of_surjective hs) (Cardinal.mk_le_of_injective hi)

end
end RoyalCourtContinuum
