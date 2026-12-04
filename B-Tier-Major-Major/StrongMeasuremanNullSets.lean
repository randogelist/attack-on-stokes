/-! Countable exceptional sets on a space of outcomes. Events are predicates and
a conull event is one whose failures form a null set. -/

namespace StrongMeasureman

universe u

/-- A σ-ideal of exceptional sets, specified on predicates. -/
structure NullIdeal (Ω : Type u) where
  null : (Ω → Prop) → Prop
  empty : null (fun _ => False)
  subset {A B : Ω → Prop} : (∀ x, A x → B x) → null B → null A
  countableUnion (A : Nat → Ω → Prop) :
    (∀ n, null (A n)) → null (fun x => ∃ n, A n x)

namespace NullIdeal

/-- Close arbitrary countable unions using the disjoint-union law. Assign each
point of a union to one of the indices covering it. The resulting disjoint
pieces are subsets of the original exceptional sets. -/
def ofDisjointUnions {Ω : Type u} (N : (Ω → Prop) → Prop)
    (empty : N (fun _ => False))
    (subset : ∀ {A B : Ω → Prop}, (∀ x, A x → B x) → N B → N A)
    (disjointUnion : ∀ A : Nat → Ω → Prop,
      (∀ i j, i ≠ j → ∀ x, A i x → A j x → False) →
      (∀ n, N (A n)) → N (fun x => ∃ n, A n x)) : NullIdeal Ω where
  null := N
  empty := empty
  subset := subset
  countableUnion A hA := by
    let index (x : Ω) := Classical.epsilon (fun n => A n x)
    let part (n : Nat) (x : Ω) := A n x ∧ index x = n
    have cover (x : Ω) (hx : ∃ n, A n x) : ∃ n, part n x :=
      ⟨index x, Classical.epsilon_spec hx, rfl⟩
    apply subset cover
    apply disjointUnion part
    · intro i j hij x hi hj
      exact hij (hi.2.symm.trans hj.2)
    · intro n
      exact subset (fun _ (hx : part n _) => hx.1) (hA n)

variable {Ω : Type u} (I : NullIdeal Ω)

def Conull (A : Ω → Prop) : Prop := I.null (fun x => ¬ A x)

/-- A single conull event can enforce every one of a sequence of conditions.
The events need not be nested. -/
theorem conull_forall_iff (A : Nat → Ω → Prop) :
    I.Conull (fun x => ∀ n, A n x) ↔ ∀ n, I.Conull (A n) := by
  constructor
  · intro hall n
    exact I.subset (B := fun x => ¬ ∀ m, A m x) (fun _ hfail hsuccess => hfail (hsuccess n)) hall
  · intro heach
    have hexceptions := I.countableUnion (fun n x => ¬ A n x) heach
    apply I.subset _ hexceptions
    intro x hfail
    exact Classical.byContradiction fun hnone =>
      hfail (fun n => Classical.byContradiction fun hn => hnone ⟨n, hn⟩)

end NullIdeal
end StrongMeasureman
