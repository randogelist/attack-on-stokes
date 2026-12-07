import AttackOnCollatz.Constructive27

/-!
# Exact modulo-27 automaton for shortcut Collatz dynamics

Because `2` is invertible modulo `27`, each shortcut branch induces a fixed
residue transition:

* even branch: `r ↦ 14 r mod 27`;
* odd branch: `r ↦ 14 (3r+1) mod 27`.

The theorem below proves that the finite automaton exactly reproduces the
modulo-27 residue of every finite shortcut iterate. This is the finite-state
basis for proving first-return coverage.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- One residue transition. The parity input is `0` for even and `1` for odd. -/
def residueStep27 (r parity : ℕ) : ℕ :=
  if parity = 0 then (14 * r) % 27 else (14 * (3 * r + 1)) % 27

/-- Division by two modulo `27`, expressed through the inverse `14`. -/
theorem half_mod_twentySeven_of_two_mul_eq {q x : ℕ}
    (h : 2 * q = x) :
    q % 27 = (14 * (x % 27)) % 27 := by
  calc
    q % 27 = (28 * q) % 27 := by
      rw [show 28 * q = 27 * q + q by ring]
      simp
    _ = (14 * x) % 27 := by
      rw [← h]
      ring
    _ = (14 * (x % 27)) % 27 := by
      simp [Nat.mul_mod]

/-- Exact one-step residue transition. -/
theorem step_mod_twentySeven (n : ℕ) :
    step n % 27 = residueStep27 (n % 27) (n % 2) := by
  unfold step residueStep27
  by_cases he : n % 2 = 0
  · simp only [he, if_pos]
    exact half_mod_twentySeven_of_two_mul_eq (by omega)
  · have ho : n % 2 = 1 := by omega
    simp only [he, if_false]
    have hhalf := half_mod_twentySeven_of_two_mul_eq
      (q := (3 * n + 1) / 2) (x := 3 * n + 1) (by omega)
    calc
      (3 * n + 1) / 2 % 27 = (14 * ((3 * n + 1) % 27)) % 27 := hhalf
      _ = (14 * (3 * (n % 27) + 1)) % 27 := by
        simp [Nat.mul_mod, Nat.add_mod]

/-- Right-recursive form of the package iterator. -/
theorem iterate_succ_right (k n : ℕ) :
    iterate (k + 1) n = step (iterate k n) := by
  induction k generalizing n with
  | zero => simp [iterate]
  | succ k ih =>
      change iterate (k + 1) (step n) = step (iterate k (step n))
      exact ih (step n)

/-- Residue trace driven by the actual parity trace of the input. -/
def residueTrace27 : ℕ → ℕ → ℕ
  | 0, n => n % 27
  | k + 1, n =>
      residueStep27 (residueTrace27 k n) (iterate k n % 2)

/-- The residue automaton is exact at every finite time. -/
theorem residueTrace27_eq_iterate_mod (k n : ℕ) :
    residueTrace27 k n = iterate k n % 27 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [residueTrace27]
      rw [ih, iterate_succ_right, step_mod_twentySeven]

/-- Section membership is exactly automaton state `20`. -/
theorem twentyModTwentySeven_iff_residueTrace_zero (n : ℕ) :
    TwentyModTwentySeven n ↔ residueTrace27 0 n = 20 := by
  rfl

/-- A first return supplies a first positive automaton return to state `20`. -/
theorem firstReturn27_residueTrace {m n : ℕ}
    (hret : FirstReturn27 m n) :
    ∃ k : ℕ,
      0 < k ∧
      residueTrace27 k n = 20 ∧
      (∀ j : ℕ, 0 < j → j < k → residueTrace27 j n ≠ 20) ∧
      iterate k n = m := by
  obtain ⟨_hn, hm, k, hk, hhit, hfirst⟩ := hret
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · rw [residueTrace27_eq_iterate_mod, iterate_eq_frontier, hhit]
    exact hm
  · intro j hj hjk htrace
    apply hfirst j hj hjk
    unfold FrontierSuper.TwentyModTwentySeven
    rw [← iterate_eq_frontier]
    rwa [← residueTrace27_eq_iterate_mod]
  · exact (iterate_eq_frontier k n).trans hhit

/-- Explicit section exits. -/
theorem residueStep27_twenty_even : residueStep27 20 0 = 10 := by
  norm_num [residueStep27]

theorem residueStep27_twenty_odd : residueStep27 20 1 = 17 := by
  norm_num [residueStep27]

/-- The unique visible expanding self-loop in the modulo-27 transition graph. -/
theorem residueStep27_twentySix_odd : residueStep27 26 1 = 26 := by
  norm_num [residueStep27]

/-- The even exit from the expanding self-loop. -/
theorem residueStep27_twentySix_even : residueStep27 26 0 = 13 := by
  norm_num [residueStep27]

/-- Both branches at residue `13` return to the section. -/
theorem residueStep27_thirteen_even : residueStep27 13 0 = 20 := by
  norm_num [residueStep27]

theorem residueStep27_thirteen_odd : residueStep27 13 1 = 20 := by
  norm_num [residueStep27]

end AttackOnCollatz
