import Erdos203.Spine.Witness

set_option autoImplicit false

namespace Erdos203

/-- Descending finite tests on a fixed bounded set of candidates have a common
survivor if every stage is nonempty. The candidate may initially depend on the stage. -/
theorem bounded_selection (P : ℕ → ℕ → Prop)
    (down : ∀ m n N, n ≤ N → P m N → P m n) (M : ℕ) :
    (∃ m ≤ M, ∀ N, P m N) ↔ ∀ N, ∃ m ≤ M, P m N := by
  constructor
  · rintro ⟨m, hm, hall⟩ N
    exact ⟨m, hm, hall N⟩
  · induction M with
    | zero =>
      intro h
      refine ⟨0, Nat.le_refl _, ?_⟩
      intro N
      obtain ⟨m, hm, hp⟩ := h N
      have he := Nat.eq_zero_of_le_zero hm
      subst m
      exact hp
    | succ M ih =>
      intro h
      by_cases ht : ∀ N, P (M + 1) N
      · exact ⟨M + 1, Nat.le_refl _, ht⟩
      obtain ⟨K, hk⟩ := Classical.not_forall.mp ht
      have hs : ∀ N, ∃ m ≤ M, P m N := by
        intro N
        obtain ⟨m, hm, hp⟩ := h (max N K)
        have hne : m ≠ M + 1 := by
          intro e
          subst m
          exact hk (down _ _ _ (Nat.le_max_right N K) hp)
        exact ⟨m, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm hne),
          down _ _ _ (Nat.le_max_left N K) hp⟩
      obtain ⟨m, hm, hp⟩ := ih hs
      exact ⟨m, Nat.le.step hm, hp⟩

end Erdos203
