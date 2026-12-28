import RoyalCourtWOB.Spine.Catalog

/-! A concrete countable example, independent of any proposed model.
Every basic cylinder contains an edge, although all finite batches can
be cut. This rules out open positive color classes, with no conclusion
about arbitrary internal colorings. -/
namespace RoyalCourtWOB

open Fusion FiniteRoute Codes
set_option autoImplicit false
noncomputable section

namespace CylinderExample

def listings : InitialListings ℕ where
  entry i n := if h : n < i then some ⟨n,h⟩ else none
  covers := by
    intro i j hj
    exact ⟨j, by simp [hj]⟩

def cellAt (i : ℕ) : Cell :=
  (Encodable.decode i : Option Cell).getD (stem 0 (fun _ => false))

theorem cellAt_encode (c : Cell) : cellAt (Encodable.encode c) = c := by
  simp [cellAt]

def appendBits (c : Cell) (x : Vertex) : Vertex :=
  fun i => if h : i < c.1 then c.2 ⟨i,h⟩ else x (i - c.1)

theorem append_continuous (c : Cell) : Continuous (appendBits c) := by
  apply continuous_pi
  intro i
  by_cases h : i < c.1
  · simpa only [appendBits, dif_pos h] using
      (continuous_const : Continuous (fun _ : Vertex => c.2 ⟨i,h⟩))
  · simpa only [appendBits, dif_neg h] using
      (continuous_apply (i - c.1) : Continuous (fun x : Vertex => x (i - c.1)))

theorem append_inj (c : Cell) : Function.Injective (appendBits c) := by
  intro x y he
  funext k
  have hh := congrFun he (k + c.1)
  have hn : ¬ k + c.1 < c.1 := by omega
  simpa only [appendBits, dif_neg hn, Nat.add_sub_cancel] using hh

theorem append_mem (c : Cell) : Set.range (appendBits c) ⊆ body c := by
  rintro _ ⟨x, rfl⟩
  change c.2 = trunc c.1 (appendBits c x)
  funext j
  simp [trunc, appendBits, j.isLt]

def book : TreeBook ℕ where
  wf := Nat.lt_wfRel.wf
  enumeration := listings
  embed i := appendBits (cellAt i)
  cont i := append_continuous (cellAt i)
  inj i := append_inj (cellAt i)

theorem hits (c : Cell) :
    ∃ e, book.unionGraph e ∧ e.1 ∈ body c ∧ e.2 ∈ body c := by
  let i := Encodable.encode c
  let z : Vertex := fun _ => false
  have hs : Set.range (book.embed i) ⊆ body c := by
    change Set.range (appendBits (cellAt (Encodable.encode c))) ⊆ body c
    rw [cellAt_encode]
    exact append_mem c
  exact ⟨(book.imageAt i false z, book.imageAt i true z), book.matched_image i z,
    hs (book.image_inside i false z), hs (book.image_inside i true z)⟩

theorem open_has_cell {U : Set Vertex} (ho : IsOpen U) {x : Vertex} (hx : x ∈ U) :
    ∃ c : Cell, body c ⊆ U := by
  by_contra hn
  have h : x ∈ Uᶜ := by
    apply (closed_recovery ho.isClosed_compl x).mpr
    intro c _
    apply (mem_cylinderCode _ c).mpr
    by_contra hnone
    apply hn
    refine ⟨c, ?_⟩
    intro y hy
    by_contra hnot
    exact hnone ⟨y,hnot,hy⟩
  exact h hx

theorem no_open (c : Vertex → Prop) (h : ProperColor book.unionGraph c) :
    ¬ IsOpen {v | c v} := by
  intro hopen
  by_cases hpos : ∃ v, c v
  · obtain ⟨v,hv⟩ := hpos
    obtain ⟨a,ha⟩ := open_has_cell (x := v) hopen hv
    obtain ⟨e,he,hx,hy⟩ := hits a
    exact h e he ⟨fun _ => ha hy, fun _ => ha hx⟩
  · obtain ⟨e,he,_,_⟩ := hits (cellAt 0)
    exact h e he ⟨fun hx => (hpos ⟨e.1,hx⟩).elim, fun hy => (hpos ⟨e.2,hy⟩).elim⟩

theorem no_continuous (c : Vertex → Bool) (hc : Continuous c) :
    ¬ ProperColor book.unionGraph (fun v => c v = true) := by
  intro h
  have ho : IsOpen ({true} : Set Bool) := isOpen_discrete _
  exact no_open _ h (ho.preimage hc)

theorem read_not_open {U : Family} (hu : Ultra U)
    (he : ExtendsFamily (edgeFilter book.unionGraph) U) :
    ¬ IsOpen {v | readColor U v} :=
  no_open _ (color_of_extension hu he)

end CylinderExample
end
end RoyalCourtWOB
