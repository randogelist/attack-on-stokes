import BKQRH_OZDI.Asymptotic.main
namespace BKQRH_OZDI.Unbounded
def Supported (B : ℕ → Prop) : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ B m
-- B is a parameter, not a recovered native BKQQRH definition.
structure Resolution (B : ℕ → Prop) where
  order : ℕ → ℕ
  error : ℕ → ℝ
  denominator : ℕ → ℕ
  eventually_order : ∀ d : ℕ, ∃ M : ℕ,
    ∀ m : ℕ, M ≤ m → B m → d ≤ order m
  eventually_small : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B m →
    (denominator m : ℝ) * error m < 1
theorem select (B : ℕ → Prop) (h : Supported B)
    (R : Resolution B) (d : ℕ) :
    ∃ m : ℕ, B m ∧ d ≤ R.order m ∧
      (R.denominator m : ℝ) * R.error m < 1 := by
  obtain ⟨M, hM⟩ := R.eventually_order d
  obtain ⟨N, hN⟩ := R.eventually_small
  obtain ⟨m, hm, hb⟩ := h (max M N)
  exact ⟨m, hb, hM m (le_trans (le_max_left M N) hm) hb,
    hN m (le_trans (le_max_right M N) hm) hb⟩
end BKQRH_OZDI.Unbounded
