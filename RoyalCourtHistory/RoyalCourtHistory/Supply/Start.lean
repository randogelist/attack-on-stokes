import RoyalCourtHistory.Supply.Matrix
import RoyalCourtHistory.Supply.Core

/-! Initial conditions for the two applications of the matrix. The only
geometrical input is the lifting of free component ultrafilters. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

structure Start (π : ℕ → ℕ) (K : Rule) (B : Set Orbit) where
  base : Rule
  forget : ∀ U, Holds U base → Holds U K
  free : ∀ U, Holds U base → Free (image U π)
  lower : ∀ U, Holds U base → ∀ u ∈ B, u ≤ cls U
  valid : ∀ p : Pattern, ∃ U, Holds U base ∧ U.large (p.test π)

namespace Initial

theorem targets (B : Set Orbit) (hB : Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ)) :
    ∃ D : Idx → Point, ∀ u ∈ B, ∃ i, cls (D i) = u := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hB
  let D (i : Idx) := if h : ∃ b : ↥B, e b = i then
      rep (Classical.choose h).val else principalAt 0
  refine ⟨D,?_⟩
  intro u hu
  let b : ↥B := ⟨u,hu⟩
  have h : ∃ c : ↥B, e c = e b := ⟨b,rfl⟩
  have he : Classical.choose h = b := e.injective (Classical.choose_spec h)
  refine ⟨e b,?_⟩
  dsimp only [D]
  rw [dif_pos h,he,cls_rep] <;> rfl

private theorem finite_tests {I : Type} (D : Point) (q : I → Test) (s : Finset I) :
    ∃ n, ∀ e ∈ s, D.large (q e) → q e n := by
  classical
  apply D.witness (p := fun n => ∀ e ∈ s, D.large (q e) → q e n)
  induction s using Finset.induction_on with
  | empty => exact D.of_forall (fun _ _ h => (Finset.notMem_empty _ h).elim)
  | insert a s _ ih =>
    have ha : D.large (fun n => D.large (q a) → q a n) := by
      by_cases h : D.large (q a)
      · exact D.mono h (fun _ hn _ => hn)
      · exact D.of_forall (fun _ hn => (h hn).elim)
    refine D.mono (D.both ha ih) ?_
    intro n hn e he
    rcases Finset.mem_insert.mp he with h | h
    · subst e
      exact hn.1
    · exact hn.2 e h

private abbrev Demand := ℕ × Idx × Test

private theorem finite_component (D : Idx → Point) (p : Pattern) (s : Finset Demand) :
    ∃ m, p.test id m ∧ ∀ e ∈ s, e.1 < m ∧
      ((D e.2.1).large e.2.2 → e.2.2 (makeMatrix.proj e.2.1 m)) := by
  classical
  let row (e : Demand) := e.2.1
  let goal (e : Demand) := e.2.2
  let bound (e : Demand) := e.1
  let v (i : Idx) := Classical.choose (finite_tests (D i) goal s)
  obtain ⟨m,hm,hproj,hbit,hlink⟩ :=
    makeMatrix.realize (s.image row) p.dom v p.val p.cols (s.sup bound + 1)
  refine ⟨m,⟨hbit,hlink⟩,?_⟩
  intro e he
  have hb : s.sup bound < m := hm
  refine ⟨lt_of_le_of_lt (Finset.le_sup (f := bound) he) hb,?_⟩
  have hi : e.2.1 ∈ s.image row := Finset.mem_image.mpr ⟨e,he,rfl⟩
  rw [hproj e.2.1 hi]
  exact Classical.choose_spec (finite_tests (D e.2.1) goal s) e he

theorem component (D : Idx → Point) (p : Pattern) :
    ∃ V : Point, Free V ∧ V.large (p.test id) ∧
      ∀ i q, (D i).large q → V.large (fun m => q (makeMatrix.proj i m)) := by
  classical
  let a (s : Finset Demand) := Classical.choose (finite_component D p s)
  have ht (s : Finset Demand) : p.test id (a s) := (Classical.choose_spec (finite_component D p s)).1
  have hd (s : Finset Demand) (e : Demand) (he : e ∈ s) :
      e.1 < a s ∧ ((D e.2.1).large e.2.2 → e.2.2 (makeMatrix.proj e.2.1 (a s))) :=
    (Classical.choose_spec (finite_component D p s)).2 e he
  obtain ⟨V,hV⟩ := finLimit (fun s => principalAt (a s))
  refine ⟨V,?_,hV _ ⟨∅,fun s _ => ht s⟩,?_⟩
  · intro n
    let e : Demand := (n,∅,fun _ => True)
    refine hV _ ⟨{e},?_⟩
    intro s hs
    exact (hd s e (hs (Finset.mem_singleton_self e))).1
  · intro i q hq
    let e : Demand := (0,i,q)
    refine hV _ ⟨{e},?_⟩
    intro s hs
    exact (hd s e (hs (Finset.mem_singleton_self e))).2 hq

def base (π : ℕ → ℕ) (K : Rule) (D : Idx → Point) : Rule :=
  {q | q ∈ K ∨ (∃ n : ℕ, q = (fun x => n < π x)) ∨
    ∃ i a, (D i).large a ∧ q = (fun x => a (makeMatrix.proj i (π x)))}

theorem projected {π : ℕ → ℕ} {K : Rule} {D : Idx → Point} {U : Point}
    (hu : Holds U (base π K D)) (i : Idx) :
    Push U (fun x => makeMatrix.proj i (π x)) (D i) := by
  have add (a : Test) (ha : (D i).large a) :
      U.large (fun x => a (makeMatrix.proj i (π x))) :=
    hu _ (Or.inr (Or.inr ⟨i,a,ha,rfl⟩))
  intro q
  refine ⟨add q,?_⟩
  intro h
  by_contra hn
  exact (U.neg (fun x => q (makeMatrix.proj i (π x)))).mp
    (add _ (((D i).neg q).mpr hn)) h

end Initial

/-- Include the prescribed filter, free component index and all projections
at once. Every finite pattern still has a witness in the resulting class. -/
def start (π : ℕ → ℕ) (K : Rule)
    (liftK : ∀ V : Point, Free V → ∃ U : Point, Holds U K ∧ Push U π V)
    (B : Set Orbit) (hB : Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ)) : Start π K B := by
  let D := Classical.choose (Initial.targets B hB)
  have cover : ∀ u ∈ B, ∃ i, cls (D i) = u := Classical.choose_spec (Initial.targets B hB)
  refine { base := Initial.base π K D, forget := ?_, free := ?_, lower := ?_, valid := ?_ }
  · intro U hU q hq
    exact hU q (Or.inl hq)
  · intro U hU n
    exact hU (fun x => n < π x) (Or.inr (Or.inl ⟨n,rfl⟩))
  · intro U hU u hu
    obtain ⟨i,hi⟩ := cover u hu
    rw [← hi]
    exact cls_le.mpr ⟨_,Initial.projected hU i⟩
  · intro p
    obtain ⟨V,hf,hp,hD⟩ := Initial.component D p
    obtain ⟨U,hK,hV⟩ := liftK V hf
    refine ⟨U,?_,(hV (p.test id)).mp hp⟩
    intro q hq
    rcases hq with h | ⟨n,rfl⟩ | ⟨i,a,ha,rfl⟩
    · exact hK q h
    · exact (hV (fun m => n < m)).mp (hf n)
    · exact (hV (fun m => a (makeMatrix.proj i m))).mp (hD i a ha)

end
end RoyalCourtHistory.Supply
