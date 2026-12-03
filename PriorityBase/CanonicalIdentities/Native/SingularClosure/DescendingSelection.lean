namespace SingularClosure.DescendingSelection

universe u

/-- Select one witness at each level, preserving the prescribed relation to
the preceding witness. -/
theorem exists_sequence {α : Type u} (level : Nat → α → Prop) (below : α → α → Prop)
    (initial : ∃ t, level 0 t)
    (next : ∀ n t, level n t → ∃ s, level (n + 1) s ∧ below s t) :
    ∃ seq : Nat → α, (∀ n, level n (seq n)) ∧ ∀ n, below (seq (n + 1)) (seq n) := by
  let step (n : Nat) (t : {x // level n x}) : {x // level (n + 1) x} :=
    ⟨Classical.choose (next n t.val t.property), (Classical.choose_spec (next n t.val t.property)).1⟩
  let seq (n : Nat) : {x // level n x} :=
    Nat.rec (motive := fun k => {x // level k x})
      ⟨Classical.choose initial, Classical.choose_spec initial⟩ step n
  exact ⟨fun n => (seq n).val, fun n => (seq n).property,
    fun n => (Classical.choose_spec (next n (seq n).val (seq n).property)).2⟩

end SingularClosure.DescendingSelection
