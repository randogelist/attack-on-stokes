import RoyalCourtHistory.Supply.Global
import RoyalCourtHistory.Supply.Extraction
import RoyalCourtHistory.Supply.Relative

/-! BX69. A point separating countable families with free component
marginals has exactly the prescribed proper suffixes. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

variable {I : Type} [LinearOrder I] {a : Thin I} {s : I → Orbit}

/-- Each common clopen test for a single stage is a starting requirement. -/
theorem lift_rule (T : Tower a s) :
    ∃ K : Rule, (∀ V : Point, Free V → ∃ U : Point, Holds U K ∧ Push U fst V) ∧
      (∀ U, Holds U K → ∀ i, U ∈ (T.b i).hull) := by
  let K : Rule := {q | ∃ i : Stages, ∀ k, ((T.b i).row k).large q}
  refine ⟨K,?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,hp⟩ := T.liftAll V hv
    refine ⟨U,?_,hp⟩
    rintro q ⟨i,hi⟩
    exact hu i q hi
  · intro U hu i q hq
    exact hu q ⟨i,hq⟩

private theorem proper_below_suffix {x y z : Orbit} (hx : Proper x y) (hy : Suffix y z) :
    Proper x z := by
  have hle : y ≤ z := by
    rcases suffix_cases hy with he | hp
    · exact he.le
    · exact hp.lt.le
  obtain ⟨U,hu⟩ := hy
  have hs : Suffix x z := by
    rw [hu]
    exact suffix_extend (cls U) hx.suffix
  exact (suffix_cases hs).resolve_left (lt_of_lt_of_le hx.lt hle).ne

/-- Countably many rows with principal component marginal together meet
only countably many stages. One stage excludes every such row. -/
private theorem free_rows_at_stage (T : Tower a s) (Q : ℕ → Point) :
    ∃ i : Stages, ∀ j, Q j ∈ (T.b i).hull → Free (image (Q j) fst) := by
  let bad (j : ℕ) : Set Stages :=
    {i | ¬ Free (image (Q j) fst) ∧ Q j ∈ (T.b i).hull}
  have few (j : ℕ) : (bad j).Countable := by
    by_cases hj : Free (image (Q j) fst)
    · have h0 : (∅ : Set Stages).Countable := Set.countable_empty
      exact h0.mono (fun _ hi => (hi.1 hj).elim)
    · exact (T.countable (Q j) hj).mono (fun _ hi => hi.2)
  obtain ⟨i,hi⟩ := a.above (⋃ j, bad j) (Set.countable_iUnion few)
  refine ⟨i,?_⟩
  intro j hj
  by_contra hn
  exact (lt_irrefl i) (hi i (Set.mem_iUnion.mpr ⟨j,hn,hj⟩))

/-- The relative separation property here applies to every point with
free component marginal. The single stage above suffices. There is no
intersection of uncountably many large subsets of the row index. -/
theorem exact_history (hs : Coherent s) (T : Tower a s) {P : Point}
    (h : ∀ i, P ∈ (T.b i).hull) (hr : Relative fst P) :
    Realizes (Set.range s) (cls P) := by
  intro t
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := a.high i
    have hp : Proper (s i) (s (a.idx j)) := (hs _ _).mpr ⟨i,hj,rfl⟩
    exact proper_below_suffix hp ⟨image P (T.b j).tag,Block.type_eq (h j) (T.typ j)⟩
  · intro ht
    by_contra hn
    obtain ⟨L,Q,_,hq,hd,he⟩ := extract_rows ht
    obtain ⟨i,hi⟩ := free_rows_at_stage T Q
    have hmiss : ¬ Suffix t (s (a.idx i)) := by
      intro hx
      rcases suffix_cases hx with e | hp
      · exact hn ⟨a.idx i,e.symm⟩
      · obtain ⟨j,_,hj⟩ := (hs _ _).mp hp
        exact hn ⟨j,hj⟩
    have hm := he (T.b i) (s (a.idx i)) (h i) (T.typ i) hmiss
    obtain ⟨q,hp,hsep⟩ := hr Q
    obtain ⟨j,hj,hne,hlarge⟩ := L.witness (L.both hm (L.both hd ((hq q).mp hp)))
    exact hsep j (hi j hj) hne hlarge

end
end RoyalCourtHistory.Supply
