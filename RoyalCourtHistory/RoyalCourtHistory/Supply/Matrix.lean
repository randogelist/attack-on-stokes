import RoyalCourtHistory.main

/-! BX40, Step 1. Each row stores a finite set of prefixes. At level k the
row admits all those prefixes if their count is at most k, and none otherwise.
This realizes every requested finite tuple and keeps the bound monotone. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

structure Matrix where
  proj : Set ℕ → ℕ → ℕ
  bit : Set ℕ → ℕ → Bool
  link : Set ℕ → Set ℕ → ℕ → ℕ → Prop
  mono : ∀ r b k l n, k ≤ l → link r b k n → link r b l n
  bound : ∀ (r : Set ℕ) (s : Finset (Set ℕ)) (k : ℕ), k < s.card →
    ∃ N : ℕ, ∀ n ≥ N, ¬ ∀ b ∈ s, link r b k n
  realize : ∀ (s a : Finset (Set ℕ)) (v : Set ℕ → ℕ) (z : Set ℕ → Bool)
    (C : Set ℕ → Finset (Set ℕ)) (N : ℕ), ∃ n ≥ N,
      (∀ i ∈ s, proj i n = v i) ∧ (∀ r ∈ a, bit r n = z r) ∧
      (∀ r ∈ a, ∀ b ∈ C r, link r b (C r).card n)

namespace MatrixCode
open scoped Classical

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Table (m : ℕ) := Word m → Fin (m+1) × Bool × Finset (Word m)

def word (m : ℕ) (s : Set ℕ) : Word m := by
  classical
  exact fun i => decide (i.val ∈ s)

private theorem separate (s : Finset (Set ℕ)) :
    ∃ M : ℕ, ∀ m ≥ M, Set.InjOn (word m) ↑s := by
  classical
  have hex (a b : Set ℕ) : ∃ n : ℕ, (n ∈ a ↔ n ∈ b) → a = b := by
    by_cases h : a = b
    · exact ⟨0,fun _ => h⟩
    by_contra hn
    apply h
    apply Set.ext
    intro n
    by_contra hf
    exact hn ⟨n,fun h' => (hf h').elim⟩
  let d (a b : Set ℕ) := Classical.choose (hex a b)
  let D (a : Set ℕ) := s.sup (d a)
  refine ⟨s.sup D + 1,?_⟩
  intro m hm a ha b hb he
  have hm' : s.sup D < m := hm
  have hd : d a b < m := lt_of_le_of_lt
    ((Finset.le_sup (s := s) (f := d a) hb).trans
      (Finset.le_sup (s := s) (f := D) ha)) hm'
  have e := congrFun he ⟨d a b,hd⟩
  apply Classical.choose_spec (hex a b)
  change d a b ∈ a ↔ d a b ∈ b
  have hw (c : Set ℕ) : word m c ⟨d a b,hd⟩ = true ↔ d a b ∈ c := by
    simp [word]
  rw [← hw a, ← hw b, e]

/-- Codes are pairs of a prefix length and a table index. A number beyond
the last table of a level can never pass the linked test. -/
def count (m : ℕ) : ℕ := Fintype.card (Table m)

def encode (m : ℕ) (t : Table m) : Fin (count m) := Fintype.equivFin (Table m) t

def readTable (m j : ℕ) : Table m :=
  if h : j < count m then (Fintype.equivFin (Table m)).symm ⟨j,h⟩
  else fun _ => (0,false,∅)

theorem read_encode (m : ℕ) (t : Table m) : readTable m (encode m t).val = t := by
  unfold readTable
  rw [dif_pos (encode m t).isLt]
  exact (Fintype.equivFin (Table m)).symm_apply_apply t

def valueAt (r : Set ℕ) (m j : ℕ) : ℕ :=
  (readTable m j (word m r)).1.val

def value (r : Set ℕ) (n : ℕ) := valueAt r (fst n) (snd n)

def testAt (r : Set ℕ) (m j : ℕ) : Bool :=
  (readTable m j (word m r)).2.1

def test (r : Set ℕ) (n : ℕ) := testAt r (fst n) (snd n)

def cols (r : Set ℕ) (m j : ℕ) : Finset (Word m) :=
  (readTable m j (word m r)).2.2

def linkedAt (r b : Set ℕ) (k m j : ℕ) : Prop :=
  j < count m ∧ (cols r m j).card ≤ k ∧ word m b ∈ cols r m j

def linked (r b : Set ℕ) (k n : ℕ) : Prop :=
  linkedAt r b k (fst n) (snd n)

theorem linked_bound (r : Set ℕ) (s : Finset (Set ℕ)) (k : ℕ) (hk : k < s.card) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ ∀ b ∈ s, linked r b k n := by
  classical
  obtain ⟨M,hM⟩ := separate s
  let top (m : ℕ) := (Finset.range (count m)).sup (pack m)
  refine ⟨(Finset.range M).sup top + 1,?_⟩
  intro n hn h
  have hn' : (Finset.range M).sup top < n := hn
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  have hc := h b hb
  have hlen : M ≤ fst n := by
    by_contra hsmall
    have hu : pack (fst n) (snd n) ≤ top (fst n) :=
      Finset.le_sup (f := pack (fst n)) (Finset.mem_range.mpr hc.1)
    rw [pack_parts] at hu
    exact (not_le_of_gt hn') (hu.trans
      (Finset.le_sup (f := top) (Finset.mem_range.mpr (lt_of_not_ge hsmall))))
  have hsub : s.image (word (fst n)) ⊆ cols r (fst n) (snd n) := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    exact (h a ha).2.2
  have he : (s.image (word (fst n))).card = s.card :=
    Finset.card_image_of_injOn (hM (fst n) hlen)
  exact (not_le_of_gt hk) (he.symm.le.trans ((Finset.card_le_card hsub).trans hc.2.1))

/-- Every sufficiently high level contains a valid code for the pattern. -/
theorem at_levels (s a : Finset (Set ℕ)) (v : Set ℕ → ℕ) (z : Set ℕ → Bool)
    (C : Set ℕ → Finset (Set ℕ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ j < count m,
      (∀ i ∈ s, value i (pack m j) = v i) ∧ (∀ r ∈ a, test r (pack m j) = z r) ∧
      (∀ r ∈ a, ∀ b ∈ C r, linked r b (C r).card (pack m j)) := by
  classical
  obtain ⟨M,hM⟩ := separate (s ∪ a)
  refine ⟨max M (s.sup v),?_⟩
  intro m hm
  have hsep := hM m ((le_max_left M (s.sup v)).trans hm)
  have hv : s.sup v ≤ m := (le_max_right M (s.sup v)).trans hm
  let key (w : Word m) :=
    if h : ∃ x ∈ s ∪ a, word m x = w then Classical.choose h else (∅ : Set ℕ)
  have hkey (x : Set ℕ) (hx : x ∈ s ∪ a) : key (word m x) = x := by
    have hh : ∃ u ∈ s ∪ a, word m u = word m x := ⟨x,hx,rfl⟩
    dsimp only [key]
    rw [dif_pos hh]
    exact hsep (Classical.choose_spec hh).1 hx (Classical.choose_spec hh).2
  let t : Table m := fun w =>
    (⟨min (v (key w)) m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      z (key w), (C (key w)).image (word m))
  let j := (encode m t).val
  have ht : readTable m j = t := read_encode m t
  refine ⟨j,(encode m t).isLt,?_,?_,?_⟩
  · intro i hi
    have hvi : v i ≤ m := (Finset.le_sup (f := v) hi).trans hv
    have he := hkey i (Finset.mem_union.mpr (Or.inl hi))
    rw [value,fst_pack,snd_pack]
    simp only [valueAt,ht,t,he,min_eq_left hvi]
  · intro r hr
    have he := hkey r (Finset.mem_union.mpr (Or.inr hr))
    rw [test,fst_pack,snd_pack]
    simp only [testAt,ht,t,he]
  · intro r hr b hb
    have he := hkey r (Finset.mem_union.mpr (Or.inr hr))
    have hj : j < count m := (encode m t).isLt
    rw [linked,fst_pack,snd_pack]
    simp only [linkedAt,cols,ht,t,he]
    exact ⟨hj,Finset.card_image_le,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩

theorem simultaneous (s a : Finset (Set ℕ)) (v : Set ℕ → ℕ) (z : Set ℕ → Bool)
    (C : Set ℕ → Finset (Set ℕ)) (N : ℕ) :
    ∃ n ≥ N, (∀ i ∈ s, value i n = v i) ∧ (∀ r ∈ a, test r n = z r) ∧
      (∀ r ∈ a, ∀ b ∈ C r, linked r b (C r).card n) := by
  obtain ⟨M,hm⟩ := at_levels s a v z C
  obtain ⟨j,_,hj⟩ := hm (max M N) (le_max_left M N)
  exact ⟨pack (max M N) j,(le_max_right M N).trans (Nat.left_le_pair _ _),hj⟩

end MatrixCode

def makeMatrix : Matrix where
  proj := MatrixCode.value
  bit := MatrixCode.test
  link := MatrixCode.linked
  mono := fun _ _ _ _ _ h e => ⟨e.1,e.2.1.trans h,e.2.2⟩
  bound := MatrixCode.linked_bound
  realize := MatrixCode.simultaneous

end
end RoyalCourtHistory.Supply
