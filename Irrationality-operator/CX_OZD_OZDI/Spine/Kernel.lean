import Mathlib
namespace CX_OZD_OZDI
theorem differential_kernel_trivial {P : Type*} [Zero P]
    (S : P → P) (relation : P → Prop)
    (hStable : ∀ p, relation p → relation (S p))
    (hEscape : ∀ p, p ≠ 0 → ∃ n : ℕ, ¬ relation (S^[n] p)) :
    ∀ p, relation p → p = 0 := by
  intro p hp
  by_contra hn
  have hAll : ∀ n : ℕ, relation (S^[n] p) := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hStable _ ih
  obtain ⟨n, he⟩ := hEscape p hn
  exact he (hAll n)
#print axioms differential_kernel_trivial
end CX_OZD_OZDI
