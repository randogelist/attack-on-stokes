import RoyalCourtWOB.Spine.Basic

namespace RoyalCourtWOB

/-- Incidence and adjacency ignore the order of the endpoints. -/
def Incident (v : Vertex) (e : Edge) : Prop :=
  e.1 = v ∨ e.2 = v

def Joins (e : Edge) (v w : Vertex) : Prop :=
  (e.1 = v ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = v)

def Adjacent (G : Graph) (v w : Vertex) : Prop :=
  ∃ e, G e ∧ Joins e v w

/-- Both orientations of an edge may occur. A leaf has one distinct neighbor. -/
def Leaf (s : Finset Edge) (v w : Vertex) : Prop :=
  v ≠ w ∧ (∃ e ∈ s, Incident v e) ∧
    ∀ e ∈ s, Incident v e → Joins e v w

/-- The finite edge-set criterion for a forest. A singleton loop fails it. -/
def Forest (G : Graph) : Prop :=
  ∀ s : Finset Edge, s.Nonempty → (∀ e ∈ s, G e) → ∃ v w, Leaf s v w

private theorem finiteSetColorable {G : Graph} (h : Forest G) (n : ℕ) :
    ∀ s : Finset Edge, s.card < n → (∀ e ∈ s, G e) →
      ∃ c : Vertex → Prop, ∀ e ∈ s, Cuts c e := by
  classical
  induction n with
  | zero =>
      intro s hcard
      exact (Nat.not_lt_zero _ hcard).elim
  | succ n ih =>
      intro s hcard hs
      by_cases hn : s.Nonempty
      · obtain ⟨v, w, hvw, ⟨f, hf, hfv⟩, hleaf⟩ := h s hn hs
        let t := s.filter (fun e => ¬ Incident v e)
        have ht (e : Edge) : e ∈ t ↔ e ∈ s ∧ ¬ Incident v e :=
          Finset.mem_filter
        have hsub : t ⊂ s := by
          refine ⟨?_, ?_⟩
          · intro e he
            exact ((ht e).mp he).1
          · intro hst
            exact ((ht f).mp (hst hf)).2 hfv
        have hsmall : t.card < n :=
          lt_of_lt_of_le (Finset.card_lt_card hsub) (Nat.le_of_lt_succ hcard)
        obtain ⟨c, hc⟩ := ih t hsmall (fun e he => hs e ((ht e).mp he).1)
        let d : Vertex → Prop := fun x => if x = v then ¬ c w else c x
        have hcut : ¬ (d v ↔ d w) := by
          by_cases hw : c w <;> simp [d, Ne.symm hvw, hw]
        refine ⟨d, ?_⟩
        intro e he
        by_cases hi : Incident v e
        · rcases hleaf e he hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · unfold Cuts
            rw [h₁, h₂]
            exact hcut
          · unfold Cuts
            rw [h₁, h₂]
            exact fun hrev => hcut hrev.symm
        · have h₁ : e.1 ≠ v := fun h₁ => hi (Or.inl h₁)
          have h₂ : e.2 ≠ v := fun h₂ => hi (Or.inr h₂)
          simpa only [Cuts, d, if_neg h₁, if_neg h₂] using
            hc e ((ht e).mpr ⟨he, hi⟩)
      · exact ⟨fun _ => False, fun e he => (hn ⟨e, he⟩).elim⟩

theorem finiteColorable {G : Graph} (h : Forest G) (edges : List Edge)
    (hs : ∀ e ∈ edges, G e) :
    ∃ c : Vertex → Prop, ∀ e ∈ edges, Cuts c e := by
  classical
  obtain ⟨c, hc⟩ := finiteSetColorable h (edges.toFinset.card + 1)
    edges.toFinset (Nat.lt_succ_self _) (fun e he => hs e (List.mem_toFinset.mp he))
  exact ⟨c, fun e he => hc e (List.mem_toFinset.mpr he)⟩

/-- A vertex-simple path with the first vertex recorded separately. -/
inductive SimplePathFrom (G : Graph) : Vertex → List Vertex → Prop where
  | nil (x : Vertex) : SimplePathFrom G x []
  | cons {x y : Vertex} {xs : List Vertex} :
      Adjacent G x y → SimplePathFrom G y xs → x ∉ y :: xs →
      SimplePathFrom G x (y :: xs)

/-- No loops, and no edge back to the start from the third or any later
vertex of a simple path. Each such edge would close a simple cycle. -/
def NoSimpleCycle (G : Graph) : Prop :=
  (∀ x, ¬ Adjacent G x x) ∧
    ∀ x y xs, SimplePathFrom G x (y :: xs) → ∀ z ∈ xs, ¬ Adjacent G x z

private theorem joinsReverse {e : Edge} {v w : Vertex} (h : Joins e v w) :
    Joins e w v := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem joinsIncident {e : Edge} {v w : Vertex} (h : Joins e v w) :
    Incident v e := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

private theorem adjacentNe {G : Graph} (h : NoSimpleCycle G)
    {v w : Vertex} (ha : Adjacent G v w) : v ≠ w := by
  intro heq
  subst w
  exact h.1 v ha

/-- Extend the head of the path until it is a leaf. The finite set r covers
every endpoint still outside the path and shrinks on each extension. -/
private theorem leafFromPath {G : Graph} (h : NoSimpleCycle G)
    (s : Finset Edge) (hs : ∀ e ∈ s, G e) (n : ℕ) :
    ∀ r : Finset Vertex, r.card < n →
    ∀ (x y : Vertex) (xs : List Vertex), SimplePathFrom G x (y :: xs) →
      (∃ e ∈ s, Joins e x y) →
      (∀ e ∈ s, ∀ z, Incident z e → z ∈ r ∨ z ∈ x :: y :: xs) →
      ∃ v w, Leaf s v w := by
  classical
  induction n with
  | zero =>
      intro r hcard
      exact (Nat.not_lt_zero _ hcard).elim
  | succ n ih =>
      intro r hcard x y xs hp hxy hcover
      by_cases hleaf : ∀ e ∈ s, Incident x e → Joins e x y
      · obtain ⟨e, he, hj⟩ := hxy
        have ha : Adjacent G x y := ⟨e, hs e he, hj⟩
        exact ⟨x, y, adjacentNe h ha, ⟨e, he, joinsIncident hj⟩, hleaf⟩
      · have hnext : ∃ f ∈ s, Incident x f ∧ ¬ Joins f x y := by
          by_contra hn
          apply hleaf
          intro f hf hi
          by_contra hnot
          exact hn ⟨f, hf, hi, hnot⟩
        obtain ⟨f, hf, hi, hnot⟩ := hnext
        have hend : ∃ z, Joins f x z := by
          rcases hi with h₁ | h₂
          · exact ⟨f.2, Or.inl ⟨h₁, rfl⟩⟩
          · exact ⟨f.1, Or.inr ⟨rfl, h₂⟩⟩
        obtain ⟨z, hj⟩ := hend
        have ha : Adjacent G x z := ⟨f, hs f hf, hj⟩
        have hfresh : z ∉ x :: y :: xs := by
          intro hz
          rcases List.mem_cons.mp hz with hzx | hz'
          · exact adjacentNe h ha hzx.symm
          rcases List.mem_cons.mp hz' with hzy | hzs
          · subst z
            exact hnot hj
          · exact h.2 x y xs hp z hzs ha
        have hrev := joinsReverse hj
        have hzr : z ∈ r :=
          (hcover f hf z (joinsIncident hrev)).resolve_right hfresh
        have hsmall : (r.erase z).card < n :=
          lt_of_lt_of_le (Finset.card_lt_card (Finset.erase_ssubset hzr))
            (Nat.le_of_lt_succ hcard)
        refine ih (r.erase z) hsmall z x (y :: xs)
          (.cons ⟨f, hs f hf, hrev⟩ hp hfresh) ⟨f, hf, hrev⟩ ?_
        intro e he u hu
        by_cases huz : u = z
        · exact Or.inr (List.mem_cons.mpr (Or.inl huz))
        rcases hcover e he u hu with hur | hus
        · exact Or.inl (Finset.mem_erase.mpr ⟨huz, hur⟩)
        · exact Or.inr (List.mem_cons.mpr (Or.inr hus))

theorem forest_of_noSimpleCycle {G : Graph} (h : NoSimpleCycle G) :
    Forest G := by
  classical
  intro s hn hs
  obtain ⟨e, he⟩ := hn
  let r : Finset Vertex := s.image Prod.fst ∪ s.image Prod.snd
  have hj : Joins e e.1 e.2 := Or.inl ⟨rfl, rfl⟩
  have ha : Adjacent G e.1 e.2 := ⟨e, hs e he, hj⟩
  have hfresh : e.1 ∉ [e.2] := by simp [adjacentNe h ha]
  refine leafFromPath h s hs (r.card + 1) r (Nat.lt_succ_self _) e.1 e.2 []
    (.cons ha (.nil _) hfresh) ⟨e, he, hj⟩ ?_
  intro f hf z hz
  left
  apply Finset.mem_union.mpr
  rcases hz with h₁ | h₂
  · exact Or.inl (Finset.mem_image.mpr ⟨f, hf, h₁⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨f, hf, h₂⟩)

end RoyalCourtWOB
