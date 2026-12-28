import RoyalCourtHistory.Spine.Embedding

/-! Binding the order embeddings to the prescribed history, and recovering the input. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

abbrev Labels := Set (Set ℕ)
abbrev InHistory (p : Set Orbit) : Set Orbit := {x | Realizes p x}

/-- The supply used in BX40. Its index type has cardinal 2^(2^aleph_0). -/
structure Markers where
  pt : Labels → Point
  weak : ∀ i, WeakP (pt i)
  avoid : ∀ ⦃i j⦄, i ≠ j → ¬ RK (pt i) (pt j)

variable {p : Set Orbit}

def seedOfInfinite (hp : (InHistory p).Infinite) : Seed p where
  d n := (hp.natEmbedding _ n).val
  mem n := (hp.natEmbedding _ n).property
  inj := fun _ _ he => (hp.natEmbedding _).injective (Subtype.ext he)

def family (b : Ladder p) (m : Markers) (i : Labels) : Orbit ↪o Orbit :=
  embedding b (m.weak i)

def Copies (p : Set Orbit) (G : Labels → Orbit ↪o Orbit) : Prop :=
  (∀ i x, Realizes p (G i x) ∧ x < G i x) ∧
  (∀ i j x y, G i x = G j y → i = j ∧ x = y) ∧
  (∀ i j x y, i ≠ j → G i x ≤ G j y → x < y) ∧
  (∀ i x, ∃ z, x ≤ G i z)

theorem family_copies (b : Ladder p) (m : Markers) : Copies p (family b m) := by
  let G := family b m
  have cmp (i j : Labels) (x y : Orbit) (hne : i ≠ j) (h : G i x ≤ G j y) : x < y :=
    cross_strict b (m.weak i) (m.weak j) (m.avoid hne) h
  refine ⟨?_,?_,cmp,?_⟩
  · intro i x
    exact ⟨lift_history b (m.weak i) (fun _ => x),lift_strict b (m.weak i) x⟩
  · intro i j x y h
    by_cases e : i = j
    · subst j
      exact ⟨rfl,(G i).injective h⟩
    · exact ((not_lt_of_ge (cmp i j x y e h.le).le) (cmp j i y x (Ne.symm e) h.ge)).elim
  · intro i x
    exact ⟨x,(lift_strict b (m.weak i) x).le⟩

abbrev UnionOf (G : Labels → Orbit ↪o Orbit) :=
  {z : Orbit // ∃ i x, G i x = z}

def enter (G : Labels → Orbit ↪o Orbit) (i : Labels) (x : Orbit) : UnionOf G :=
  ⟨G i x,i,x,rfl⟩

/-- Only defined on the union of the copies. -/
def recover (G : Labels → Orbit ↪o Orbit) (z : UnionOf G) : Orbit :=
  Classical.choose (Classical.choose_spec z.property)

theorem recover_witness (G : Labels → Orbit ↪o Orbit) (z : UnionOf G) :
    ∃ i, G i (recover G z) = z.val :=
  ⟨Classical.choose z.property,Classical.choose_spec (Classical.choose_spec z.property)⟩

theorem recover_enter {G : Labels → Orbit ↪o Orbit} (h : Copies p G)
    (i : Labels) (x : Orbit) : recover G (enter G i x) = x := by
  obtain ⟨j,hj⟩ := recover_witness G (enter G i x)
  exact (h.2.1 j i _ x hj).2

theorem recover_strict {G : Labels → Orbit ↪o Orbit} (h : Copies p G) :
    StrictMono (recover G) := by
  intro u v huv
  obtain ⟨i,hi⟩ := recover_witness G u
  obtain ⟨j,hj⟩ := recover_witness G v
  have hc : G i (recover G u) < G j (recover G v) := by
    rw [hi,hj]
    exact huv
  by_cases e : i = j
  · subst j
    exact (G i).lt_iff_lt.mp hc
  · exact h.2.2.1 i j _ _ e hc.le

end
end RoyalCourtHistory
