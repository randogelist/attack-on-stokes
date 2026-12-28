import RoyalCourtHistory.main

/-! Disjoint presentations of ultrafilter sums and their clopen hulls. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

/-- The fibers of the tag are pairwise disjoint supports. -/
structure Block where
  row : ℕ → Point
  tag : ℕ → ℕ
  supported : ∀ i, (row i).large (fun z => tag z = i)

namespace Block

def hull (b : Block) : Set Point :=
  {P | ∀ q : ℕ → Prop, (∀ i, (b.row i).large q) → P.large q}

theorem row_mem (b : Block) (i : ℕ) : b.row i ∈ b.hull := fun _ h => h i

/-- Take the sum on the original carrier, forgetting the auxiliary index. -/
def blend (b : Block) (L : Point) : Point where
  large p := L.large (fun i => (b.row i).large p)
  all := L.of_forall (fun i => (b.row i).all)
  mono := fun {_p _q} h a => L.mono h (fun i hi => (b.row i).mono hi a)
  both := fun {_p _q} h k => L.mono (L.both h k) (fun i a => (b.row i).both a.1 a.2)
  neg p := by
    refine Iff.trans ?_ (L.neg (fun i => (b.row i).large p))
    exact L.congr (L.of_forall (fun i => (b.row i).neg p))

theorem blend_mem (b : Block) (L : Point) : b.blend L ∈ b.hull :=
  fun _ h => L.of_forall h

theorem blend_tag (b : Block) (L : Point) : image (b.blend L) b.tag = L := by
  apply Point.ext
  intro p
  change L.large (fun i => (b.row i).large (fun z => p (b.tag z))) ↔ L.large p
  apply L.congr
  apply L.of_forall
  intro i
  refine Iff.trans ?_ ((b.row i).const_iff (p i))
  exact (b.row i).congr ((b.row i).mono (b.supported i) (fun _ hz => by rw [hz]))

variable {b : Block} {P : Point}

/-- A point in the hull is the sum with the tag as its outer projection. -/
theorem mem_iff (h : P ∈ b.hull) (q : ℕ → Prop) :
    P.large q ↔ (image P b.tag).large (fun i => (b.row i).large q) := by
  change P.large q ↔ P.large (fun z => (b.row (b.tag z)).large q)
  apply P.congr
  refine h _ ?_
  intro i
  by_cases hi : (b.row i).large q
  · refine (b.row i).mono ((b.row i).both (b.supported i) hi) ?_
    intro z hz
    rw [hz.1]
    exact ⟨fun _ => hi, fun _ => hz.2⟩
  · refine (b.row i).mono ((b.row i).both (b.supported i) (((b.row i).neg q).mpr hi)) ?_
    intro z hz
    rw [hz.1]
    exact ⟨fun hq => (hz.2 hq).elim, fun hq => (hi hq).elim⟩

theorem «push» (h : P ∈ b.hull) :
    Push P (fun z => pack (b.tag z) z) (rows (image P b.tag) b.row) := by
  intro p
  refine Iff.trans ?_ (mem_iff h (fun z => p (pack (b.tag z) z))).symm
  change (image P b.tag).large (fun i => (b.row i).large (fun z => p (pack i z))) ↔ _
  apply (image P b.tag).congr
  refine (image P b.tag).of_forall ?_
  intro i
  exact (b.row i).congr ((b.row i).mono (b.supported i) (fun _ hz => by rw [hz]))

theorem unpush (h : P ∈ b.hull) : Push (rows (image P b.tag) b.row) snd P := by
  intro p
  change P.large p ↔ (image P b.tag).large
    (fun i => (b.row i).large (fun z => p (snd (pack i z))))
  simpa only [snd_pack] using mem_iff h p

theorem type_eq (h : P ∈ b.hull) {t : Orbit} (ht : ∀ i, cls (b.row i) = t) :
    cls P = prod (cls (image P b.tag)) t := by
  let L := image P b.tag
  have he : (fun i => cls (b.row i)) = fun _ => t := funext ht
  calc
    cls P = cls (rows L b.row) := cls_eq.mpr ⟨⟨snd, unpush h⟩, ⟨_, Block.push h⟩⟩
    _ = sumType L (fun i => cls (b.row i)) := (sum_cls L b.row).symm
    _ = sumType L (fun _ => t) := by rw [he]
    _ = cls (tensor L (rep t)) := rfl
    _ = prod (cls L) t := by rw [← prod_cls, cls_rep]

theorem blend_type (L : Point) {t : Orbit} (ht : ∀ i, cls (b.row i) = t) :
    cls (b.blend L) = prod (cls L) t := by
  rw [type_eq (b.blend_mem L) ht, blend_tag]

end Block

theorem free_of_proper {x y : Orbit} (h : Proper x y) : ∃ U, Free U ∧ cls U = y := by
  obtain ⟨U,hu,rfl⟩ := h
  obtain ⟨V,rfl⟩ := has_rep x
  exact ⟨tensor U V, free_rows hu (fun _ => V), (prod_cls U V).symm⟩

/-- Disjoint union over components, with a pair of indices as the global tag. -/
def mixed (b : ℕ → Block) : Block where
  row i := image ((b (fst i)).row (snd i)) (pack (fst i))
  tag z := pack (fst z) ((b (fst z)).tag (snd z))
  supported i := by
    change ((b (fst i)).row (snd i)).large (fun z =>
      pack (fst (pack (fst i) z)) ((b (fst (pack (fst i) z))).tag
        (snd (pack (fst i) z))) = i)
    refine ((b (fst i)).row (snd i)).mono ((b (fst i)).supported (snd i)) ?_
    intro z hz
    rw [fst_pack, snd_pack, hz, pack_parts]

theorem mixed_row_iff (b : ℕ → Block) (m i : ℕ) (q : ℕ → Prop) :
    ((mixed b).row (pack m i)).large q ↔ ((b m).row i).large (fun k => q (pack m k)) := by
  simp only [mixed, fst_pack, snd_pack, image]

theorem mixed_type {b : ℕ → Block} {t : Orbit} (ht : ∀ m k, cls ((b m).row k) = t)
    (i : ℕ) : cls ((mixed b).row i) = t := by
  let U := (b (fst i)).row (snd i)
  refine Eq.trans ?_ (ht (fst i) (snd i))
  apply cls_eq.mpr
  refine ⟨⟨_, push_image U (pack (fst i))⟩, ⟨snd, ?_⟩⟩
  intro p
  change U.large p ↔ U.large (fun z => p (snd (pack (fst i) z)))
  simp only [snd_pack]

theorem mixed_iff {b : ℕ → Block} {P : Point} {m : ℕ}
    (hm : P.large (fun z => fst z = m)) :
    P ∈ (mixed b).hull ↔ image P snd ∈ (b m).hull := by
  constructor
  · intro h q hq
    have hc : P.large (fun z => fst z = m → q (snd z)) := by
      refine h _ ?_
      intro i
      change ((b (fst i)).row (snd i)).large
        (fun k => fst (pack (fst i) k) = m → q (snd (pack (fst i) k)))
      simp only [fst_pack, snd_pack]
      by_cases hi : fst i = m
      · rw [hi]
        exact ((b m).row (snd i)).mono (hq (snd i)) (fun _ hk _ => hk)
      · exact ((b (fst i)).row (snd i)).of_forall (fun _ he => (hi he).elim)
    exact P.mono (P.both hm hc) (fun _ hz => hz.2 hz.1)
  · intro h q hq
    have hh : P.large (fun z => q (pack m (snd z))) :=
      h (fun k => q (pack m k)) (fun i => (mixed_row_iff b m i q).mp (hq (pack m i)))
    refine P.mono (P.both hm hh) ?_
    intro z hz
    have hk := hz.2
    rwa [← hz.1, pack_parts] at hk

end
end RoyalCourtHistory.Supply
