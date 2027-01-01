import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixWord

/-!
Finite prefix optimization at one source. Each node remembers the
common initial segment of the original inverse words. The objective
therefore uses the original weight even after several splits.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- An empty extension is allowed, so distinct indices for the same
word cannot both be selected. -/
def Free (ids : Finset ℕ) (word : ℕ → List ℕ) : Prop :=
  ∀ i ∈ ids, ∀ j ∈ ids, ∀ w : List ℕ, word j = word i ++ w → i = j

namespace Trie

def rest (word : ℕ → List ℕ) (i : ℕ) : List ℕ := (word i).tail

def branch (ids : Finset ℕ) (word : ℕ → List ℕ) (b : ℕ) : Finset ℕ :=
  ids.filter fun i => word i = b :: rest word i

def score (p : List ℕ) (ids : Finset ℕ) (word : ℕ → List ℕ) : ℝ :=
  ∑ i ∈ ids, weight (p ++ word i)

def stop (p : List ℕ) (ids : Finset ℕ) (word : ℕ → List ℕ) : ℝ :=
  if ∃ i ∈ ids, word i = [] then weight p else 0

/-- The recursion parameter bounds the remaining word lengths. At
depth zero only the empty word is available. If absent, take nothing. -/
def value : ℕ → List ℕ → Finset ℕ → (ℕ → List ℕ) → ℝ
  | 0, p, ids, word => stop p ids word
  | n+1, p, ids, word =>
      if ids = ∅ then 0
      else
        max (stop p ids word)
          (value n (p ++ [0]) (branch ids word 0) (rest word) +
           value n (p ++ [1]) (branch ids word 1) (rest word))

/-- Witness and universal upper bound with a common objective. -/
structure Correct (p : List ℕ) (ids : Finset ℕ) (word : ℕ → List ℕ) (v : ℝ) : Prop where
  realizes : ∃ s ⊆ ids, Free s word ∧ score p s word = v
  bounds : ∀ s ⊆ ids, Free s word → score p s word ≤ v

variable {ids s t : Finset ℕ} {word : ℕ → List ℕ} {p : List ℕ}

private theorem stop_witness (p : List ℕ) (ids : Finset ℕ) (word : ℕ → List ℕ) :
    ∃ s ⊆ ids, Free s word ∧ score p s word = stop p ids word := by
  unfold stop
  split
  · rename_i h
    obtain ⟨i,hi,he⟩ := h
    refine ⟨{i}, ?_, ?_, ?_⟩
    · intro j hj
      rw [mem_singleton.mp hj]
      exact hi
    · intro j hj k hk w hw
      exact (mem_singleton.mp hj).trans (mem_singleton.mp hk).symm
    · simp [score, he]
  · exact ⟨∅, empty_subset _, by simp [Free], by simp [score]⟩

private theorem stop_bound (hs : s ⊆ ids) (hf : Free s word)
    (he : ∃ i ∈ s, word i = []) :
    score p s word ≤ stop p ids word := by
  obtain ⟨i,hi,hw⟩ := he
  have h : s = {i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      exact (hf i hi j hj (word j) (by rw [hw, List.nil_append])).symm
    · rintro rfl
      exact hi
  have hex : ∃ j ∈ ids, word j = [] := ⟨i,hs hi,hw⟩
  rw [h, stop, if_pos hex]
  simp [score, hw]

private theorem branch_cases (hb : ∀ i ∈ s, Binary (word i))
    (he : ¬ ∃ i ∈ s, word i = []) :
    branch s word 0 ∪ branch s word 1 = s := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
  · intro hi
    cases hw : word i with
    | nil => exact (he ⟨i,hi,hw⟩).elim
    | cons b u =>
      have h := hb i hi b (by simp [hw])
      apply mem_union.mpr
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · exact Or.inl (mem_filter.mpr ⟨hi, by simp [rest, hw]⟩)
      · exact Or.inr (mem_filter.mpr ⟨hi, by simp [rest, hw]⟩)

private theorem shrink {b : ℕ} (hs : s ⊆ ids) :
    branch s word b ⊆ branch ids word b := by
  intro i hi
  obtain ⟨h,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs h,e⟩

private theorem peel {b : ℕ} (hf : Free s word) :
    Free (branch s word b) (rest word) := by
  intro i hi j hj w e
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  apply hf i hi j hj w
  rw [ej, ei, List.cons_append, e]

private theorem heads {a b i j : ℕ} {w : List ℕ}
    (hi : i ∈ branch ids word a) (hj : j ∈ branch ids word b)
    (e : word j = word i ++ w) :
    b = a ∧ rest word j = rest word i ++ w := by
  rw [(mem_filter.mp hj).2, (mem_filter.mp hi).2, List.cons_append] at e
  exact List.cons.inj e

private theorem join_free (hs : s ⊆ branch ids word 0) (ht : t ⊆ branch ids word 1)
    (fs : Free s (rest word)) (ft : Free t (rest word)) :
    Free (s ∪ t) word := by
  intro i hi j hj w e
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact fs i hi j hj w (heads (hs hi) (hs hj) e).2
  · exact ((by decide : (1:ℕ) ≠ 0) (heads (hs hi) (ht hj) e).1).elim
  · exact ((by decide : (0:ℕ) ≠ 1) (heads (ht hi) (hs hj) e).1).elim
  · exact ft i hi j hj w (heads (ht hi) (ht hj) e).2

private theorem shift_score {b : ℕ} (hs : s ⊆ branch ids word b) :
    score p s word = score (p ++ [b]) s (rest word) := by
  unfold score
  apply sum_congr rfl
  intro i hi
  rw [List.append_assoc]
  exact congrArg (fun u => weight (p ++ u)) (mem_filter.mp (hs hi)).2

private theorem join_score (p : List ℕ) (hs : s ⊆ branch ids word 0)
    (ht : t ⊆ branch ids word 1) :
    score p (s ∪ t) word =
      score (p ++ [0]) s (rest word) + score (p ++ [1]) t (rest word) := by
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := (mem_filter.mp (hs hi)).2.symm.trans (mem_filter.mp (ht hj)).2
    exact (by decide : (0:ℕ) ≠ 1) (List.cons.inj e).1
  rw [← shift_score (p := p) hs, ← shift_score (p := p) ht]
  unfold score
  rw [sum_union hd]

/-- One step of the maximization. The empty-word option excludes every
other candidate. In its absence the two head filters partition a free
selection and their optima can be attained simultaneously. -/
theorem split_correct {u v : ℝ} (hb : ∀ i ∈ ids, Binary (word i))
    (h0 : Correct (p ++ [0]) (branch ids word 0) (rest word) u)
    (h1 : Correct (p ++ [1]) (branch ids word 1) (rest word) v) :
    Correct p ids word (max (stop p ids word) (u+v)) := by
  constructor
  · rcases le_total (u+v) (stop p ids word) with h | h
    · rw [max_eq_left h]
      exact stop_witness p ids word
    · rw [max_eq_right h]
      obtain ⟨s,hs,fs,es⟩ := h0.realizes
      obtain ⟨t,ht,ft,et⟩ := h1.realizes
      refine ⟨s ∪ t, ?_, join_free hs ht fs ft, ?_⟩
      · intro i hi
        rcases mem_union.mp hi with hmem | hmem
        · exact (mem_filter.mp (hs hmem)).1
        · exact (mem_filter.mp (ht hmem)).1
      · rw [join_score p hs ht, es, et]
  · intro s hs hf
    by_cases he : ∃ i ∈ s, word i = []
    · exact (stop_bound hs hf he).trans (le_max_left _ _)
    · have h := branch_cases (s := s) (word := word) (fun i hi => hb i (hs hi)) he
      have l : branch s word 0 ⊆ branch ids word 0 := shrink hs
      have r : branch s word 1 ⊆ branch ids word 1 := shrink hs
      have e := join_score p l r
      rw [h] at e
      rw [e]
      exact (add_le_add (h0.bounds _ l (peel hf)) (h1.bounds _ r (peel hf))).trans
        (le_max_right _ _)

theorem correct (n : ℕ) (p : List ℕ) (ids : Finset ℕ) (word : ℕ → List ℕ)
    (hb : ∀ i ∈ ids, Binary (word i))
    (hl : ∀ i ∈ ids, (word i).length ≤ n) :
    Correct p ids word (value n p ids word) := by
  induction n generalizing p ids word with
  | zero =>
    rw [value]
    refine ⟨stop_witness p ids word, ?_⟩
    intro s hs hf
    by_cases h : s = ∅
    · rw [h, score, sum_empty]
      unfold stop
      split
      · exact weight_nonneg p
      · exact le_rfl
    · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
      have he : word i = [] := by
        have hlen := hl i (hs hi)
        cases hw : word i with
        | nil => rfl
        | cons b t => simp [hw] at hlen
      exact stop_bound hs hf ⟨i,hi,he⟩
  | succ n ih =>
    have child (b : ℕ) : Correct (p ++ [b]) (branch ids word b) (rest word)
        (value n (p ++ [b]) (branch ids word b) (rest word)) := by
      apply ih
      · intro i hi
        obtain ⟨hi,e⟩ := mem_filter.mp hi
        have h := hb i hi
        rw [e] at h
        exact fun a ha => h a (List.mem_cons_of_mem _ ha)
      · intro i hi
        obtain ⟨hi,e⟩ := mem_filter.mp hi
        have h := hl i hi
        rw [e, List.length_cons] at h
        exact Nat.le_of_succ_le_succ h
    rw [value]
    split
    · rename_i he
      subst ids
      constructor
      · exact ⟨∅, empty_subset _, by simp [Free], by simp [score]⟩
      · intro s hs _
        have h : s = ∅ := Finset.Subset.antisymm hs (empty_subset _)
        simp [h, score]
    · exact split_correct hb (child 0) (child 1)

end Trie

def optimum (ids : Finset ℕ) (word : ℕ → List ℕ) : ℝ :=
  Trie.value (ids.sup fun i => (word i).length) [] ids word

theorem attain (ids : Finset ℕ) (word : ℕ → List ℕ)
    (hb : ∀ i ∈ ids, Binary (word i)) :
    ∃ s ⊆ ids, Free s word ∧ (∑ i ∈ s, weight (word i)) = optimum ids word := by
  have h := Trie.correct (ids.sup fun i => (word i).length) [] ids word hb
    (fun i hi => Finset.le_sup (f := fun j => (word j).length) hi)
  simpa only [Trie.score, List.nil_append, optimum] using h.realizes

theorem dominates (ids : Finset ℕ) (word : ℕ → List ℕ)
    (hb : ∀ i ∈ ids, Binary (word i)) {s : Finset ℕ} (hs : s ⊆ ids)
    (hf : Free s word) :
    (∑ i ∈ s, weight (word i)) ≤ optimum ids word := by
  have h := Trie.correct (ids.sup fun i => (word i).length) [] ids word hb
    (fun i hi => Finset.le_sup (f := fun j => (word j).length) hi)
  simpa only [Trie.score, List.nil_append, optimum] using h.bounds s hs hf

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
