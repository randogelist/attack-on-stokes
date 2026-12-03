/-! Selecting one strictly increasing sequence from countably many recurrent tests. -/

namespace NativeTopology

/-- At stage `n` take a passing index beyond the previous selection. -/
theorem selectIncreasing (P : Nat → Nat → Prop)
    (late : ∀ n lower, ∃ m, lower ≤ m ∧ P n m) :
    ∃ φ : Nat → Nat, (∀ n, φ n < φ (n + 1)) ∧ ∀ n, P n (φ n) := by
  let pick (n lower : Nat) := Classical.choose (late n lower)
  have spec (n lower : Nat) : lower ≤ pick n lower ∧ P n (pick n lower) :=
    Classical.choose_spec (late n lower)
  let φ : Nat → Nat := Nat.rec (pick 0 0) (fun n previous => pick (n + 1) (previous + 1))
  refine ⟨φ, fun n => (spec (n + 1) (φ n + 1)).1, ?_⟩
  intro n
  cases n with
  | zero => exact (spec 0 0).2
  | succ n => exact (spec (n + 1) (φ n + 1)).2

end NativeTopology
