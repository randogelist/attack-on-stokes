import HypothesisDischarge
import Dagger.Partition

set_option autoImplicit false

/-!
# Canonical actual Collatz restart profile

The restart, terminal roots, and uniqueness results are inherited from the
arithmetic Dagger construction. Its ordinary map is explicitly identified
with the map used by HypothesisDischarge and BrutalChain.

All masses below use the original harmonic weights on positive n <= N.
The exact cutoff is the least K with N < 2^(2^K). No numerical profile is
assumed, and the layer-splitting field is derived from the actual partition.

This is a noncomputable mathematical profile: deciding failed first passage
is not provided by a bounded orbit calculation. No analytic smallness or
predecessor-density assertion is proved here. User compiler validation is
required for this new module.
-/

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Exact identification of the two retained ordinary dynamics -/

theorem STEP_EQ (n : ℕ) : JointCollatz.step n = C n := rfl

theorem ITER_EQ (k n : ℕ) : JointCollatz.iter k n = iterate C k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change JointCollatz.iter k (JointCollatz.step n) = iterate C k (C n)
      rw [STEP_EQ]
      exact ih (C n)

theorem GOOD_IFF_REACHES (n : ℕ) :
    CollatzHypothesisDischarge.Good n ↔ JointCollatz.Reaches n := by
  change (∃ k, iterate C k n = 1) ↔ (∃ k, JointCollatz.iter k n = 1)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).trans hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).symm.trans hk⟩

theorem BAD_IFF_DAGGER_BAD (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ CollatzDagger.Bad n := by
  unfold CollatzHypothesisDischarge.Bad CollatzDagger.Bad
  rw [GOOD_IFF_REACHES]

theorem ACTUAL_RESTART_IS_ORBIT_POINT {n : ℕ}
    (hn : 0 < n) (hj : CollatzDagger.J n ≠ 0) :
    ∃ t, iterate C t n = CollatzDagger.J n := by
  rcases CollatzDagger.J_orbit hn hj with ⟨t, ht⟩
  exact ⟨t, (ITER_EQ t n).symm.trans ht⟩

theorem ACTUAL_RESTART_ARITHMETIC {n : ℕ}
    (hn : 1 < n) (hj : CollatzDagger.J n ≠ 0) :
    0 < CollatzDagger.J n ∧
    (CollatzDagger.J n) ^ 2 ≤ n ∧
    n < 4 * (CollatzDagger.J n) ^ 2 ∧
    CollatzDagger.J n < n :=
  CollatzDagger.successful_restart hn hj

/-! ## Actual disjoint failure layers -/

/-- k successful square-root restarts, followed by first failure. -/
def failureLayer (k n : ℕ) : Prop :=
  ∃ r : ℕ, CollatzDagger.isFailure r ∧ CollatzDagger.fibre r k n

/-- First failure on one of attempts 1,...,k. -/
def absorbed (k n : ℕ) : Prop := ∃ i : ℕ, i < k ∧ failureLayer i n

theorem FAILURE_LAYER_BAD {k n : ℕ} (h : failureLayer k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨r, hr, hf⟩
  exact (BAD_IFF_DAGGER_BAD n).2 (CollatzDagger.bad_of_fibre hr hf)

theorem BAD_IFF_EXISTS_FAILURE_LAYER (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ ∃ k, failureLayer k n := by
  constructor
  · intro hn
    rcases CollatzDagger.bad_has_terminal ((BAD_IFF_DAGGER_BAD n).1 hn) with
      ⟨k, r, hr, hf⟩
    exact ⟨k, r, hr, hf⟩
  · rintro ⟨k, hk⟩
    exact FAILURE_LAYER_BAD hk

theorem FAILURE_LAYER_UNIQUE {i j n : ℕ}
    (hi : failureLayer i n) (hj : failureLayer j n) : i = j := by
  rcases hi with ⟨r, hr, hir⟩
  rcases hj with ⟨s, hs, hjs⟩
  exact (CollatzDagger.terminal_unique hr hs hir.2 hjs.2).1

theorem ABSORBED_SUCC (k n : ℕ) :
    absorbed (k + 1) n ↔ absorbed k n ∨ failureLayer k n := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    by_cases hik : i = k
    · exact Or.inr (hik ▸ hLayer)
    · exact Or.inl ⟨i, by omega, hLayer⟩
  · rintro (⟨i, hi, hLayer⟩ | hLayer)
    · exact ⟨i, by omega, hLayer⟩
    · exact ⟨k, by omega, hLayer⟩

theorem ABSORBED_LAYER_DISJOINT (k n : ℕ) :
    absorbed k n → ¬ failureLayer k n := by
  rintro ⟨i, hi, hLayer⟩ hk
  have heq := FAILURE_LAYER_UNIQUE hLayer hk
  omega

theorem ABSORBED_BAD {k n : ℕ} (h : absorbed k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨i, _, hi⟩
  exact FAILURE_LAYER_BAD hi

theorem FAILURE_LAYER_KILLS {k n : ℕ} (h : failureLayer k n) :
    CollatzDagger.jiter (k + 1) n = 0 := by
  rcases h with ⟨r, hr, hf⟩
  rw [CollatzDagger.jiter_add, hf.2]
  change CollatzDagger.J r = 0
  exact hr.2

theorem KILLED_PERSISTS {i k n : ℕ} (hik : i ≤ k)
    (hi : CollatzDagger.jiter i n = 0) :
    CollatzDagger.jiter k n = 0 := by
  have hk : k = i + (k - i) := by omega
  rw [hk, CollatzDagger.jiter_add, hi, CollatzDagger.jiter_zero_start]

theorem KILLED_HAS_LAYER (k n : ℕ) (hn : 0 < n)
    (hk : CollatzDagger.jiter k n = 0) : absorbed k n := by
  induction k generalizing n with
  | zero =>
      change n = 0 at hk
      omega
  | succ k ih =>
      by_cases hj : CollatzDagger.J n = 0
      · have hn1 : 1 < n := by
          by_contra h
          have hnEq : n = 1 := by omega
          have hJone : CollatzDagger.J n = 1 :=
            (congrArg CollatzDagger.J hnEq).trans CollatzDagger.J_one
          omega
        have hb := CollatzDagger.bad_of_failure hn1 hj
        refine ⟨0, Nat.zero_lt_succ k, n, ?_, hn, rfl⟩
        exact ⟨CollatzDagger.bad_ge_five hb, hj⟩
      · have hjpos : 0 < CollatzDagger.J n := Nat.pos_of_ne_zero hj
        have htail : CollatzDagger.jiter k (CollatzDagger.J n) = 0 := hk
        rcases ih (CollatzDagger.J n) hjpos htail with ⟨i, hi, r, hr, hf⟩
        refine ⟨i + 1, by omega, r, hr, hn, ?_⟩
        exact hf.2

/-- Identifies the layer union with actual dagger absorption, not a surrogate. -/
theorem ABSORBED_IFF_JITER_ZERO (k n : ℕ) :
    absorbed k n ↔ 0 < n ∧ CollatzDagger.jiter k n = 0 := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    refine ⟨(FAILURE_LAYER_BAD hLayer).1, ?_⟩
    exact KILLED_PERSISTS (by omega) (FAILURE_LAYER_KILLS hLayer)
  · rintro ⟨hn, hk⟩
    exact KILLED_HAS_LAYER k n hn hk

end CollatzActualProfile
