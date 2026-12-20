import FrontierSuper.FirstReturn27

/-!
# Canonical partial first-return map on `20 mod 27`

The first-return relation is deterministic.  This module defines the canonical
least positive return time when one exists, its return value, and proves that
all `FirstReturn27` witnesses agree with that selector.

The definitions are partial through an explicit `HasPositiveReturn27` premise;
no global return theorem is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

open scoped Classical

/-- The orbit has a positive return to the selected section. -/
def HasPositiveReturn27 (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ TwentyModTwentySeven (iter shortcut k n)

/-- Canonical least positive return time, with zero used when no return exists. -/
noncomputable def firstReturnTime27 (n : ℕ) : ℕ :=
  if h : HasPositiveReturn27 n then Nat.find h else 0

/-- Canonical return value selected by `firstReturnTime27`. -/
noncomputable def firstReturnValue27 (n : ℕ) : ℕ :=
  iter shortcut (firstReturnTime27 n) n

theorem firstReturnTime27_spec {n : ℕ}
    (h : HasPositiveReturn27 n) :
    0 < firstReturnTime27 n ∧
      TwentyModTwentySeven (iter shortcut (firstReturnTime27 n) n) := by
  unfold firstReturnTime27
  rw [dif_pos h]
  exact Nat.find_spec h

theorem firstReturnTime27_min {n k : ℕ}
    (h : HasPositiveReturn27 n)
    (hk : 0 < k ∧ TwentyModTwentySeven (iter shortcut k n)) :
    firstReturnTime27 n ≤ k := by
  unfold firstReturnTime27
  rw [dif_pos h]
  exact Nat.find_min' h hk

/-- The canonical selector is a genuine first return. -/
theorem firstReturn27_canonical {n : ℕ}
    (hsource : TwentyModTwentySeven n)
    (hreturn : HasPositiveReturn27 n) :
    FirstReturn27 (firstReturnValue27 n) n := by
  have hspec := firstReturnTime27_spec hreturn
  refine ⟨hsource, ?_, firstReturnTime27 n, hspec.1, rfl, ?_⟩
  · exact hspec.2
  · intro j hj hjlt hjsection
    have hmin := firstReturnTime27_min hreturn ⟨hj, hjsection⟩
    omega

/-- Positive first-return step counts are unique. -/
theorem firstReturn27_steps_unique
    {m₁ m₂ n s₁ s₂ : ℕ}
    (h₁ : TwentyModTwentySeven n ∧ TwentyModTwentySeven m₁ ∧
      0 < s₁ ∧ iter shortcut s₁ n = m₁ ∧
      ∀ j : ℕ, 0 < j → j < s₁ →
        ¬ TwentyModTwentySeven (iter shortcut j n))
    (h₂ : TwentyModTwentySeven n ∧ TwentyModTwentySeven m₂ ∧
      0 < s₂ ∧ iter shortcut s₂ n = m₂ ∧
      ∀ j : ℕ, 0 < j → j < s₂ →
        ¬ TwentyModTwentySeven (iter shortcut j n)) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h₂.2.2.2.2 s₁ h₁.2.2.1 hlt)
      (by rw [h₁.2.2.2.1]; exact h₁.2.1)
  · exact (h₁.2.2.2.2 s₂ h₂.2.2.1 hgt)
      (by rw [h₂.2.2.2.1]; exact h₂.2.1)

/-- The first-return relation is functional in its source. -/
theorem firstReturn27_target_unique {m₁ m₂ n : ℕ}
    (h₁ : FirstReturn27 m₁ n) (h₂ : FirstReturn27 m₂ n) :
    m₁ = m₂ := by
  obtain ⟨hn₁, hm₁, s₁, hs₁, hhit₁, hfirst₁⟩ := h₁
  obtain ⟨hn₂, hm₂, s₂, hs₂, hhit₂, hfirst₂⟩ := h₂
  have hsteps : s₁ = s₂ := firstReturn27_steps_unique
    ⟨hn₁, hm₁, hs₁, hhit₁, hfirst₁⟩
    ⟨hn₂, hm₂, hs₂, hhit₂, hfirst₂⟩
  rw [← hhit₁, ← hhit₂, hsteps]

/-- Every relational witness agrees with the canonical return value. -/
theorem firstReturn27_eq_canonical {m n : ℕ}
    (hret : FirstReturn27 m n) :
    m = firstReturnValue27 n := by
  have hreturn : HasPositiveReturn27 n := by
    obtain ⟨_hn, hm, s, hs, hhit, _hfirst⟩ := hret
    exact ⟨s, hs, by rw [hhit]; exact hm⟩
  exact firstReturn27_target_unique hret
    (firstReturn27_canonical hret.1 hreturn)

end FrontierSuper
