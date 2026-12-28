import RoyalCourtHistory.Supply.Block
import RoyalCourtHistory.Supply.Forest

/-! BX68. Give each forest vertex a disjoint block of copies of its type.
Sibling hulls are separated by the successive prefixes of different labels.
Each point therefore belongs to at most countably many hulls per component. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

namespace HullBuilder
open scoped Classical

private def wordCode (s : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack (if k ∈ s then 1 else 0) (wordCode s k)

private theorem word_bit {s t : Set ℕ} {n k : ℕ} (hn : n < k)
    (he : wordCode s k = wordCode t k) : n ∈ s ↔ n ∈ t := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | h
    · have htail := congrArg snd he
      simp only [wordCode, snd_pack] at htail
      exact ih h htail
    · subst n
      have hbit := congrArg fst he
      simp only [wordCode, fst_pack] at hbit
      by_cases a : k ∈ s <;> by_cases b : k ∈ t <;> simp [a,b] at hbit ⊢

/-- At the formal root use the original natural numbers as the rows. -/
private def root : Block where
  row i :=
    { large := fun p => p i
      all := True.intro
      mono := fun {_p _q} h a => a i h
      both := fun {_p _q} h k => ⟨h,k⟩
      neg := fun _ => Iff.rfl }
  tag := id
  supported _ := rfl

/-- In child s, row i uses the parent indices (i,k,s restricted to k). -/
private def groupRows (b : Block) (s : Set ℕ) (i : ℕ) : Block where
  row k := b.row (pack i (pack k (wordCode s k)))
  tag z := fst (snd (b.tag z))
  supported k := by
    refine (b.row _).mono (b.supported (pack i (pack k (wordCode s k)))) ?_
    intro z hz
    rw [hz, snd_pack, fst_pack]

private def child (b : Block) (s : Set ℕ) (U : Point) : Block where
  row i := (groupRows b s i).blend U
  tag z := fst (b.tag z)
  supported i := by
    change U.large (fun k => (b.row (pack i (pack k (wordCode s k)))).large
      (fun z => fst (b.tag z) = i))
    refine U.of_forall ?_
    intro k
    refine (b.row _).mono (b.supported (pack i (pack k (wordCode s k)))) ?_
    intro z hz
    rw [hz, fst_pack]

private theorem child_root_type (s : Set ℕ) (U : Point) (i : ℕ) :
    cls ((child root s U).row i) = cls U := by
  apply cls_eq.mpr
  refine ⟨⟨fun k => pack i (pack k (wordCode s k)), ?_⟩, ⟨fun z => fst (snd z), ?_⟩⟩
  · intro p
    exact Iff.rfl
  · intro p
    change U.large p ↔ U.large (fun k => p (fst (snd (pack i (pack k (wordCode s k))))))
    simp only [snd_pack, fst_pack]

private theorem child_type {b : Block} {x : Orbit} (hb : ∀ i, cls (b.row i) = x)
    (s : Set ℕ) (U : Point) (i : ℕ) :
    cls ((child b s U).row i) = prod (cls U) x :=
  Block.blend_type (b := groupRows b s i) U (fun k => hb (pack i (pack k (wordCode s k))))

private theorem child_subset (b : Block) (s : Set ℕ) (U : Point) :
    (child b s U).hull ⊆ b.hull := by
  intro P hp q hq
  exact hp q (fun i => U.of_forall (fun k => hq (pack i (pack k (wordCode s k)))))

private def test (b : Block) (s : Set ℕ) (n z : ℕ) : Prop :=
  n < fst (snd (b.tag z)) ∧ snd (snd (b.tag z)) = wordCode s (fst (snd (b.tag z)))

private theorem child_test {b : Block} {s : Set ℕ} {P U : Point} (hu : Free U)
    (h : P ∈ (child b s U).hull) (n : ℕ) : P.large (test b s n) := by
  refine h _ ?_
  intro i
  change U.large (fun k => (b.row (pack i (pack k (wordCode s k)))).large (test b s n))
  refine U.mono (hu n) ?_
  intro k hk
  refine (b.row _).mono (b.supported (pack i (pack k (wordCode s k)))) ?_
  intro z hz
  unfold test
  constructor
  · simpa only [hz, snd_pack, fst_pack] using hk
  · simp only [hz, snd_pack, fst_pack]

private theorem child_unique {b : Block} {s t : Set ℕ} {U V P : Point}
    (hu : Free U) (hv : Free V)
    (hs : P ∈ (child b s U).hull) (ht : P ∈ (child b t V).hull) : s = t := by
  apply Set.ext
  intro n
  obtain ⟨z,hz,hz'⟩ := P.witness (P.both (child_test hu hs n) (child_test hv ht n))
  exact word_bit hz.1 (hz.2.symm.trans hz'.2)

variable {J : Type} [LinearOrder J]

private def prior (B : J → Block) : Option J → Block
  | none => root
  | some i => B i

/-- A recursion on the parent relation, using its strict descent. -/
private theorem parent_rule (f : Forest J) (m : ℕ) (op : J → Block → Block) :
    ∃ B : J → Block, ∀ j, B j = op j (prior B (f.parent m j)) := by
  classical
  let F (j : J) (prev : ∀ i, i < j → Block) : Block :=
    op j (if h : ∃ i, f.parent m j = some i then
      prev (Classical.choose h) (f.lt (Classical.choose_spec h)) else root)
  let B := f.wf.fix (C := fun _ => Block) F
  refine ⟨B,?_⟩
  intro j
  have he : B j = F j (fun i _ => B i) := f.wf.fix_eq (C := fun _ => Block) F j
  rw [he]
  dsimp only [F]
  by_cases h : ∃ i, f.parent m j = some i
  · rw [dif_pos h]
    exact congrArg (fun t : Option J => op j (prior B t)) (Classical.choose_spec h).symm
  · have hn : f.parent m j = none := by
      cases hj : f.parent m j with
      | none => rfl
      | some i => exact (h ⟨i,hj⟩).elim
    rw [dif_neg h, hn] <;> rfl

private def factor (t : J → Orbit) (j : J) (U : Point) : Option J → Prop
  | none => cls U = t j
  | some i => prod (cls U) (t i) = t j

theorem component_data (f : Forest J) (t : J → Orbit)
    (ht : ∀ i, ∃ U, Free U ∧ cls U = t i)
    (hs : ∀ ⦃i j⦄, i < j → Proper (t i) (t j)) (code : J ↪ Set ℕ) (m : ℕ) :
    ∃ B : J → Block, (∀ i k, cls ((B i).row k) = t i) ∧
      (∀ a b, f.parent m b = some a → (B b).hull ⊆ (B a).hull) ∧
      (∀ a b, f.parent m a = f.parent m b → ∀ P : Point,
        P ∈ (B a).hull → P ∈ (B b).hull → a = b) := by
  have hex (j : J) : ∃ U, Free U ∧ factor t j U (f.parent m j) := by
    cases he : f.parent m j with
    | none => exact ht j
    | some i =>
      obtain ⟨U,hu,hv⟩ := hs (f.lt he)
      exact ⟨U,hu,hv.symm⟩
  let U (j : J) := Classical.choose (hex j)
  have hu (j : J) : Free (U j) := (Classical.choose_spec (hex j)).1
  have hv (j : J) : factor t j (U j) (f.parent m j) :=
    (Classical.choose_spec (hex j)).2
  obtain ⟨B,hB⟩ := parent_rule f m (fun j b => child b (code j) (U j))
  refine ⟨B,?_,?_,?_⟩
  · intro j
    refine f.wf.induction (C := fun i => ∀ k, cls ((B i).row k) = t i) j ?_
    intro i ih k
    have hh := hv i
    rw [hB i]
    cases he : f.parent m i with
    | none =>
      rw [he] at hh
      exact (child_root_type (code i) (U i) k).trans hh
    | some a =>
      rw [he] at hh
      exact (child_type (b := B a) (ih a (f.lt he)) (code i) (U i) k).trans hh
  · intro a b he
    rw [hB b, he]
    exact child_subset (B a) (code b) (U b)
  · intro a b he P ha hb
    rw [hB a, he] at ha
    rw [hB b] at hb
    exact code.injective (child_unique (hu a) (hu b) ha hb)

end HullBuilder

structure Components (J : Type) [LinearOrder J] (f : Forest J) (t : J → Orbit) where
  block : ℕ → J → Block
  type_eq : ∀ m i k, cls ((block m i).row k) = t i
  nested : ∀ {m i j}, f.Anc m i j → (block m j).hull ⊆ (block m i).hull
  countable : ∀ (m : ℕ) (P : Point), Set.Countable {i | P ∈ (block m i).hull}

def makeComponents {J : Type} [LinearOrder J] (f : Forest J) (t : J → Orbit)
    (ht : ∀ i, ∃ U, Free U ∧ cls U = t i)
    (hs : ∀ ⦃i j⦄, i < j → Proper (t i) (t j)) (code : J ↪ Set ℕ) : Components J f t := by
  let data := HullBuilder.component_data f t ht hs code
  let B (m : ℕ) := Classical.choose (data m)
  have hB (m : ℕ) := Classical.choose_spec (data m)
  refine { block := B, type_eq := fun m => (hB m).1, nested := ?_, countable := ?_ }
  · intro m i j hij P hp
    exact f.down (P := fun a => P ∈ (B m a).hull)
      (fun a b he hb => (hB m).2.1 a b he hb) hij hp
  · intro m P
    exact f.countable m (fun i => P ∈ (B m i).hull)
      (fun a b he hb => (hB m).2.1 a b he hb)
      (fun a b he => (hB m).2.2 a b he P)

end
end RoyalCourtHistory.Supply
