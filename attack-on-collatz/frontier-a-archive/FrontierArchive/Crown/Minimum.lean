import FrontierArchive.Crown.FirstPassage

/-!
Canonical attained forward minima for the actual shortcut map.
The routing clock is the first arrival at the source's own orbit minimum.
No termination or global cycle-exclusion statement is used.
-/

noncomputable section

namespace CollatzHalfHeight

def Bad (n : ℕ) : Prop := 0 < n ∧ ∀ k : ℕ, iter k n ≠ 1

def Collatz : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, iter k n = 1

private theorem orbit_value_exists (n : ℕ) :
    ∃ m : ℕ, ∃ k : ℕ, iter k n = m := ⟨n, 0, rfl⟩

def rho (n : ℕ) : ℕ := by
  classical
  exact Nat.find (orbit_value_exists n)

theorem rho_attained (n : ℕ) : ∃ k : ℕ, iter k n = rho n := by
  classical
  exact Nat.find_spec (orbit_value_exists n)

theorem rho_le_iter (n k : ℕ) : rho n ≤ iter k n := by
  classical
  exact Nat.find_min' (orbit_value_exists n) ⟨k, rfl⟩

theorem rho_le_self (n : ℕ) : rho n ≤ n := by
  simpa only [iter_zero] using rho_le_iter n 0

theorem rho_pos {n : ℕ} (hn : 0 < n) : 0 < rho n := by
  obtain ⟨k, hk⟩ := rho_attained n
  rw [← hk]
  exact iter_pos hn k

theorem rho_idempotent (n : ℕ) : rho (rho n) = rho n := by
  apply Nat.le_antisymm (rho_le_self (rho n))
  obtain ⟨r, hr⟩ := rho_attained n
  obtain ⟨s, hs⟩ := rho_attained (rho n)
  have h := rho_le_iter n (r + s)
  rw [iter_add, hr, hs] at h
  exact h

def hitTime (n : ℕ) : ℕ := by
  classical
  exact Nat.find (rho_attained n)

theorem minimum_firstHit (n : ℕ) : FirstHit n (rho n) (hitTime n) := by
  classical
  refine ⟨Nat.find_spec (rho_attained n), ?_⟩
  intro k hk
  exact Nat.find_min (rho_attained n) hk

theorem rho_odd {n : ℕ} (hn : 0 < n) : rho n % 2 = 1 := by
  have hp := rho_pos hn
  have hs := rho_le_iter (rho n) 1
  rw [rho_idempotent] at hs
  simp only [iter_succ, iter_zero] at hs
  by_cases heven : rho n % 2 = 0
  · simp only [shortcut, heven, if_true] at hs
    omega
  · omega

theorem bad_iter {n : ℕ} (hn : Bad n) (k : ℕ) : Bad (iter k n) := by
  refine ⟨iter_pos hn.1 k, ?_⟩
  intro t ht
  apply hn.2 (k + t)
  rw [iter_add]
  exact ht

theorem bad_rho {n : ℕ} (hn : Bad n) : Bad (rho n) := by
  obtain ⟨k, hk⟩ := rho_attained n
  rw [← hk]
  exact bad_iter hn k

def E (e : ℕ) : Prop := Bad e ∧ rho e = e

theorem bad_minimum_root {n : ℕ} (hn : Bad n) : E (rho n) :=
  ⟨bad_rho hn, rho_idempotent n⟩

def rootOddCount (n : ℕ) : ℕ := oddCount n (hitTime n)

theorem collatz_iff_bad_empty : Collatz ↔ ∀ n : ℕ, ¬ Bad n := by
  classical
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn.1
    exact hn.2 k hk
  · intro h n hn
    by_contra hhit
    apply h n
    refine ⟨hn, ?_⟩
    intro k hk
    exact hhit ⟨k, hk⟩

theorem roots_empty_iff_collatz : (∀ e : ℕ, ¬ E e) ↔ Collatz := by
  rw [collatz_iff_bad_empty]
  constructor
  · intro h n hn
    exact h (rho n) (bad_minimum_root hn)
  · intro h e he
    exact h e he.1

end CollatzHalfHeight
