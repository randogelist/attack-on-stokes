import RoyalCourtContinuum.Projection.Spine.Regularity

/-! A pointwise projection may depend on the target ultrafilter. If each
row uses only finitely many membership tests, the tests must separate
all ultrafilters. Compactness then forces the sharp cardinal lower bound. -/
set_option autoImplicit false
namespace RoyalCourtContinuum.Projection
noncomputable section
open scoped Cardinal
universe u

variable {α β : Type u}

def WindowProjection (α β : Type u) : Prop :=
  ∃ (V : Ultrafilter β) (q : β → Ultrafilter α → α),
    (∀ i, ∃ t : Finset (Set α), ∀ U W : Ultrafilter α,
      (∀ A ∈ t, A ∈ U ↔ A ∈ W) → q i U = q i W) ∧
    ∀ U, V.map (fun i => q i U) = U

def Separates (t : β → Finset (Set α)) : Prop :=
  ∀ U W : Ultrafilter α, (∀ i, ∀ A ∈ t i, A ∈ U ↔ A ∈ W) → U = W

/-- Two point sequences agreeing on a large set for a test give the same answer. -/
private theorem test_agree {ι : Type u} (L : Ultrafilter ι) (x y : ι → α) (B : Set α)
    (h : {s | y s ∈ B ↔ x s ∈ B} ∈ L) :
    B ∈ L.map y ↔ B ∈ L.map x := by
  change {s | y s ∈ B} ∈ L ↔ {s | x s ∈ B} ∈ L
  exact ⟨fun hy => large_mono (large_inter h hy) (fun _ hs => hs.1.mp hs.2),
    fun hx => large_mono (large_inter h hx) (fun _ hs => hs.1.mpr hs.2)⟩

private theorem some_agree {ι : Type u} (L : Ultrafilter ι) (x y : ι → α) (A : Set α)
    (he : L.map y = L.map x) : ∃ s, y s ∈ A ↔ x s ∈ A := by
  have same : {s | y s ∈ A} ∈ L ↔ {s | x s ∈ A} ∈ L := by
    change A ∈ L.map y ↔ A ∈ L.map x
    rw [he]
  by_cases hm : {s | x s ∈ A} ∈ L
  · obtain ⟨s,hs⟩ := Ultrafilter.nonempty_of_mem (large_inter (same.mpr hm) hm)
    exact ⟨s,iff_of_true hs.1 hs.2⟩
  · have hn : {s | y s ∈ A} ∉ L := fun h => hm (same.mp h)
    obtain ⟨s,hs⟩ := Ultrafilter.nonempty_of_mem
      (large_inter (Ultrafilter.compl_mem_iff_notMem.mpr hn)
        (Ultrafilter.compl_mem_iff_notMem.mpr hm))
    exact ⟨s,iff_of_false hs.1 hs.2⟩

open Filter in
/-- Each subset is already fixed by a representative map built from a finite
union of the separating windows. A contrary choice gives two ultrafilters
which agree on all windows but disagree on that subset. -/
theorem cover_of_separation [Infinite α] (t : β → Finset (Set α)) (h : Separates t) :
    FiniteCover α (Finset β) := by
  classical
  choose q hf ht using fun s : Finset β => finite_sampler α (s.biUnion t)
  let f (s : Finset β) (a : α) := q s (pure a)
  refine ⟨f, ?_, ?_⟩
  · intro s
    apply (hf s).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨pure a,rfl⟩
  intro A
  by_contra hn
  have fail (s : Finset β) : ∃ x, ¬ (f s x ∈ A ↔ x ∈ A) := by
    by_contra hx
    apply hn
    refine ⟨s,Set.ext ?_⟩
    intro x
    change f s x ∈ A ↔ x ∈ A
    exact Classical.byContradiction fun hnx => hx ⟨x,hnx⟩
  choose x hx using fail
  let y (s : Finset β) := f s (x s)
  let L := Ultrafilter.of (atTop : Filter (Finset β))
  have he : L.map y = L.map x := by
    unfold Separates at h
    apply h
    intro i B hB
    apply test_agree
    have hh : {s : Finset β | y s ∈ B ↔ x s ∈ B} ∈ (atTop : Filter (Finset β)) := by
      apply mem_of_superset (mem_atTop ({i} : Finset β))
      intro s hs
      have hbi : B ∈ s.biUnion t :=
        Finset.mem_biUnion.mpr ⟨i,Finset.singleton_subset_iff.mp hs,hB⟩
      exact (ht s B hbi (pure (x s))).trans Ultrafilter.mem_pure
    exact Ultrafilter.of_le (atTop : Filter (Finset β)) hh
  obtain ⟨s,hs⟩ := some_agree L x y A he
  exact hx s hs

theorem size_of_separation [Infinite α] [Infinite β] (t : β → Finset (Set α))
    (h : Separates t) : (2 : Cardinal.{u}) ^ #α ≤ #β := by
  have hz := cover_iff_size.mp (cover_of_separation t h)
  rwa [Cardinal.mk_finset_of_infinite β] at hz

theorem window_iff_size [Infinite α] [Infinite β] :
    WindowProjection α β ↔ (2 : Cardinal.{u}) ^ #α ≤ #β := by
  constructor
  · rintro ⟨V,q,hq,hU⟩
    choose t ht using hq
    apply size_of_separation t
    intro U W he
    have eq : (fun i => q i U) = (fun i => q i W) :=
      funext (fun i => ht i U W (he i))
    exact (hU U).symm.trans ((congrArg (fun f : β → α => V.map f) eq).trans (hU W))
  · intro h
    obtain ⟨V,q,_,ht,hw⟩ := sampler_with_windows_of_le h
    exact ⟨V,q,hw,universal_of_tables ht⟩

end
end RoyalCourtContinuum.Projection
