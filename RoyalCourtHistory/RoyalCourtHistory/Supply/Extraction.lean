import RoyalCourtHistory.Supply.Block

/-! BX69. Compare an arbitrary disjoint presentation of a later cut
with the fixed family at an earlier cut, on the same underlying carrier. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

private theorem earlier_hull {T L P : Point} {f g : ℕ → ℕ}
    (hf : Push (rows L (fun _ => T)) f P)
    (hg : Push P g (rows L (fun _ => T)))
    {b : Block} {v : Orbit} (hp : P ∈ b.hull) (hv : ∀ i, cls (b.row i) = v)
    (hn : ¬ Suffix (cls T) v) :
    L.large (fun j => image T (fun k => f (pack j k)) ∈ b.hull) := by
  let M := image P b.tag
  let A : ℕ → Point := fun _ => T
  let F (z : ℕ) := pack (b.tag (f z)) (f z)
  let G (z : ℕ) := g (snd z)
  have hF : Push (rows L A) F (rows M b.row) := hf.trans (Block.push hp)
  have hG : Push (rows M b.row) G (rows L A) := (Block.unpush hp).trans hg
  rcases tags_comparable hF hG with ⟨s,hs⟩ | ⟨s,hs⟩
  · have hb : M.large (fun i => Suffix (cls T) (cls (b.row i))) :=
      suffix_in_rows (T := T) hG hF hs
    obtain ⟨i,hi⟩ := M.witness hb
    rw [hv i] at hi
    exact (hn hi).elim
  · have he := recover_rows hF (recovered_tag hF hG hs)
    refine L.mono he ?_
    intro i hi q hq
    have hu : (rows (Tag A F i) b.row).large (fun z => q (snd z)) := by
      change (Tag A F i).large (fun j => (b.row j).large (fun k => q (snd (pack j k))))
      simp only [snd_pack]
      exact (Tag A F i).of_forall hq
    rw [← hi] at hu
    change T.large (fun k => q (snd (pack (b.tag (f (pack i k))) (f (pack i k))))) at hu
    simp only [snd_pack] at hu
    exact hu

/-- The same sequence works for every earlier hull. The large set of
indices may depend on the hull. -/
theorem extract_rows {t : Orbit} {P : Point} (h : Proper t (cls P)) :
    ∃ (L : Point) (Q : ℕ → Point), Free L ∧
      (∀ q, P.large q ↔ L.large (fun j => (Q j).large q)) ∧
      L.large (fun j => Q j ≠ P) ∧
      (∀ (b : Block) (v : Orbit), P ∈ b.hull → (∀ k, cls (b.row k) = v) →
        ¬ Suffix t v → L.large (fun j => Q j ∈ b.hull)) := by
  obtain ⟨T,rfl⟩ := has_rep t
  have hlt := h.lt
  obtain ⟨L,hl,hcut⟩ := h
  rw [prod_cls] at hcut
  obtain ⟨f,hf⟩ := (cls_eq.mp hcut).1
  obtain ⟨g,hg⟩ := (cls_eq.mp hcut).2
  let Q (j : ℕ) := image T (fun k => f (pack j k))
  refine ⟨L,Q,hl,fun q => hf q,L.of_forall ?_,?_⟩
  · intro j he
    have hj : cls (Q j) ≤ cls T := cls_le.mpr ⟨_, push_image T (fun k => f (pack j k))⟩
    rw [he] at hj
    exact (not_le_of_gt hlt) hj
  · intro b v hp hv hn
    exact earlier_hull (T := T) (L := L) hf hg hp hv hn

end
end RoyalCourtHistory.Supply
