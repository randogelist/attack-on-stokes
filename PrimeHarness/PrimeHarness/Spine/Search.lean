import Mathlib

/-!
A level d is an arbitrary natural index. The test takes a level and then a modulus.
The Boolean part is independent of the meaning assigned to each level.
-/
set_option autoImplicit false

namespace PrimeHarness

abbrev Test := ℕ → ℕ → Bool

/-- Only per-level facts are required. No hypothesis asserts success at every level. -/
structure Harness where
  check : Test
  Valid : ℕ → Prop
  sound : ∀ d M, check d M = true → Valid d
  eventual : ∀ d, Valid d → ∃ B : ℕ, ∀ M : ℕ, B ≤ M → check d M = true

/-- Search exponents 1 to fuel, keeping the earliest witness. A missing result
only describes this finite prefix. The base is deliberately unrestricted here. -/
def search (C : Test) (p d : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match search C p d n with
    | some k => some k
    | none => if C d (p ^ (n + 1)) = true then some (n + 1) else none

/-- A witness can be checked without repeating the search. -/
def verify (C : Test) (p d k : ℕ) : Bool :=
  decide (Nat.Prime p ∧ 0 < k ∧ C d (p ^ k) = true)

theorem verify_iff (C : Test) (p d k : ℕ) :
    verify C p d k = true ↔ Nat.Prime p ∧ 0 < k ∧ C d (p ^ k) = true := by
  simp only [verify, decide_eq_true_eq]

theorem search_some (C : Test) (p d fuel k : ℕ)
    (hs : search C p d fuel = some k) :
    0 < k ∧ k ≤ fuel ∧ C d (p ^ k) = true := by
  induction fuel with
  | zero => simp [search] at hs
  | succ n ih =>
    rw [search] at hs
    cases hprev : search C p d n with
    | none =>
      by_cases h : C d (p ^ (n+1)) = true
      · have hk : n+1 = k := by simpa [hprev, h] using hs
        subst k
        exact ⟨Nat.succ_pos _, le_rfl, h⟩
      · simp [hprev, h] at hs
    | some j =>
      have he : j = k := by simpa [hprev] using hs
      subst j
      obtain ⟨hpos, hle, htest⟩ := ih hprev
      exact ⟨hpos, hle.trans (Nat.le_succ n), htest⟩

theorem search_none_iff (C : Test) (p d fuel : ℕ) :
    search C p d fuel = none ↔
      ∀ k : ℕ, 0 < k → k ≤ fuel → C d (p ^ k) ≠ true := by
  induction fuel with
  | zero =>
    constructor
    · intro _ k hpos hle
      omega
    · intro _
      rfl
  | succ n ih =>
    constructor
    · intro hs k hk hle
      rw [search] at hs
      cases hprev : search C p d n with
      | some j => simp [hprev] at hs
      | none =>
        by_cases he : k = n+1
        · subst k
          intro h
          simp [hprev, h] at hs
        · exact ih.mp hprev k hk (by omega)
    · intro h
      have hprev : search C p d n = none :=
        ih.mpr fun k hk hle => h k hk (hle.trans (Nat.le_succ n))
      have hlast := h (n+1) (Nat.succ_pos _) le_rfl
      rw [search, hprev]
      simp [hlast]

theorem search_first (C : Test) (p d fuel k : ℕ)
    (hs : search C p d fuel = some k) :
    ∀ j : ℕ, 0 < j → j < k → C d (p ^ j) ≠ true := by
  induction fuel with
  | zero => simp [search] at hs
  | succ n ih =>
    rw [search] at hs
    cases hprev : search C p d n with
    | some i =>
      have he : i = k := by simpa [hprev] using hs
      subst i
      exact ih hprev
    | none =>
      by_cases h : C d (p ^ (n+1)) = true
      · have he : n+1 = k := by simpa [hprev, h] using hs
        intro j hj hjk
        exact (search_none_iff C p d n).mp hprev j hj (by omega)
      · simp [hprev, h] at hs

/-- The semidecision succeeds if some finite prefix returns an exponent. -/
def HaltsTrue (C : Test) (p d : ℕ) : Prop :=
  ∃ fuel k : ℕ, search C p d fuel = some k

theorem halts_iff (C : Test) (p d : ℕ) :
    HaltsTrue C p d ↔ ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true := by
  constructor
  · rintro ⟨fuel, k, hk⟩
    obtain ⟨hpos, _, hcheck⟩ := search_some C p d fuel k hk
    exact ⟨k, hpos, hcheck⟩
  · rintro ⟨k, hpos, hcheck⟩
    cases hs : search C p d k with
    | none => exact ((search_none_iff C p d k).mp hs k hpos le_rfl hcheck).elim
    | some j => exact ⟨k, j, hs⟩

theorem halts_iff_verified (C : Test) {p : ℕ} (hp : Nat.Prime p) (d : ℕ) :
    HaltsTrue C p d ↔ ∃ k : ℕ, verify C p d k = true := by
  rw [halts_iff]
  simp only [verify_iff, hp, true_and]

end PrimeHarness
