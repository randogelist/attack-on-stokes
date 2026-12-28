import RoyalCourtHistory.Supply.Core

/-! Linked columns force the weak P property relative to the points
whose component marginal is free. The error sets are bounded on components. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

def Decr (D : ℕ → Test) : Prop := ∀ i j, i ≤ j → ∀ n, D j n → D i n

def column (π : ℕ → ℕ) (D : ℕ → Test) (r b : Idx) (n : ℕ) : Prop :=
  ∃ k : ℕ, D k n ∧ makeMatrix.link r b (k+1) (π n)

def OKSeq (π : ℕ → ℕ) (D : ℕ → Test) (U : Point) : Prop :=
  Decr D → (∀ k, U.large (D k)) → ∃ r : Idx, ∀ b : Idx, U.large (column π D r b)

def Relative (π : ℕ → ℕ) (U : Point) : Prop :=
  ∀ Q : ℕ → Point, ∃ q, U.large q ∧ ∀ i,
    Free (image (Q i) π) → Q i ≠ U → ¬ (Q i).large q

/-- At the identity projection relative separation is exactly the separation
clause of WeakP. Freeness is required separately for the point itself. -/
theorem weakP_iff (U : Point) : WeakP U ↔ Free U ∧ Relative id U := by
  constructor
  · intro h
    exact ⟨h.free,h.sep⟩
  · rintro ⟨hf,hs⟩
    exact ⟨hf,hs⟩

private theorem large_family {I : Type} (V : Point) (f : I → Test) (s : Finset I)
    (h : ∀ i ∈ s, V.large (f i)) : V.large (fun n => ∀ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact V.of_forall (fun _ _ h' => (Finset.notMem_empty _ h').elim)
  | insert i s _ ih =>
    have h₀ := h i (Finset.mem_insert_self i s)
    have h₁ := ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))
    refine V.mono (V.both h₀ h₁) ?_
    intro n hn j hj
    rcases Finset.mem_insert.mp hj with he | hs
    · subst j
      exact hn.1
    · exact hn.2 j hs

/-- If Q misses D k, every large column must use a level at most k
on a Q-large set. The link bound then permits at most k such columns. -/
theorem column_bound {π : ℕ → ℕ} {D : ℕ → Test} {Q : Point} {k : ℕ}
    (hd : Decr D) (hf : Free (image Q π)) (hq : ¬ Q.large (D k))
    (r : Idx) (s : Finset Idx) (hs : ∀ b ∈ s, Q.large (column π D r b)) :
    s.card ≤ k := by
  by_contra hn
  obtain ⟨N,hN⟩ := makeMatrix.bound r s k (lt_of_not_ge hn)
  have hc := large_family Q (column π D r) s hs
  have ht : Q.large (fun n => N < π n) := hf N
  obtain ⟨n,hbound,hmiss,hall⟩ := Q.witness (Q.both ht (Q.both ((Q.neg _).mpr hq) hc))
  apply hN (π n) hbound.le
  intro b hb
  obtain ⟨j,hj,hlink⟩ := hall b hb
  have hlt : j < k := lt_of_not_ge (fun h => hmiss (hd k j h n hj))
  exact makeMatrix.mono r b (j+1) k (π n) (Nat.succ_le_of_lt hlt) hlink

private theorem fresh_column (bad : ℕ → Set Idx) (h : ∀ i, (bad i).Finite) :
    ∃ b : Idx, ∀ i, b ∉ bad i := by
  classical
  by_contra hn
  have hc : (⋃ i, bad i).Countable := Set.countable_iUnion (fun i => (h i).countable)
  have ha : (Set.univ : Set Idx).Countable := by
    refine hc.mono ?_
    intro b _
    by_contra hm
    exact hn ⟨b,fun i hi => hm (Set.mem_iUnion.mpr ⟨i,hi⟩)⟩
  letI : Countable Idx := Set.countable_univ_iff.mp ha
  obtain ⟨f,hf⟩ := exists_surjective_nat Idx
  let d : Idx := {i | i ∉ f i}
  obtain ⟨n,he⟩ := hf d
  have hiff : n ∈ f n ↔ n ∉ f n := by
    change n ∈ f n ↔ n ∈ d
    rw [he]
  have no : n ∉ f n := fun hm => hiff.mp hm hm
  exact no (hiff.mpr no)

theorem relative {π : ℕ → ℕ} {U : Point} (h : ∀ D, OKSeq π D U) : Relative π U := by
  classical
  intro Q
  have hex (i : ℕ) : ∃ q : Test, U.large q ∧ (Q i ≠ U → ¬ (Q i).large q) := by
    by_cases he : Q i = U
    · exact ⟨fun _ => True,U.all,fun hn => (hn he).elim⟩
    obtain ⟨q,hq,hmiss⟩ := Point.test_of_ne (Ne.symm he)
    exact ⟨q,hq,fun _ => hmiss⟩
  let q (i : ℕ) := Classical.choose (hex i)
  let D (k n : ℕ) := ∀ i ∈ Finset.range (k+1), q i n
  have hD : Decr D := by
    intro i j hij n hn e he
    exact hn e (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp he) (Nat.succ_le_succ hij)))
  have hu : ∀ k, U.large (D k) := fun k =>
    large_family U q (Finset.range (k+1)) (fun i _ => (Classical.choose_spec (hex i)).1)
  have miss (i : ℕ) (hne : Q i ≠ U) : ¬ (Q i).large (D i) := by
    intro hi
    apply (Classical.choose_spec (hex i)).2 hne
    exact (Q i).mono hi (fun _ hn => hn i (Finset.mem_range.mpr (Nat.lt_succ_self i)))
  obtain ⟨r,hr⟩ := h D hD hu
  let bad (i : ℕ) : Set Idx :=
    {b | Free (image (Q i) π) ∧ Q i ≠ U ∧ (Q i).large (column π D r b)}
  have hfin (i : ℕ) : (bad i).Finite := by
    by_contra hinf
    have hi : (bad i).Infinite := hinf
    obtain ⟨s,hsub,he⟩ := hi.exists_subset_card_eq (i+1)
    have hlt : i < s.card := lt_of_lt_of_le (Nat.lt_succ_self i) he.ge
    have each (b : Idx) (hb : b ∈ s) : Free (image (Q i) π) ∧ Q i ≠ U ∧
        (Q i).large (column π D r b) := hsub hb
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) hlt)
    have ht := each b hb
    exact (not_le_of_gt hlt)
      (column_bound hD ht.1 (miss i ht.2.1) r s (fun a ha => (each a ha).2.2))
  obtain ⟨b,hb⟩ := fresh_column bad hfin
  exact ⟨column π D r b,hr b,fun i hf he hi => hb i ⟨hf,he,hi⟩⟩

end
end RoyalCourtHistory.Supply
