import AttackOnCollatz.PrefixIdentities
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Exact valuation budget for consecutive odd shortcut steps

An all-odd shortcut block satisfies

    2^k * (T^k(n) + 1) = 3^k * (n + 1).

Since powers of two and three are coprime, such a block forces `2^k ∣ n+1`.
Consequently its length is bounded by the two-adic valuation of `n+1`.
This is the first concrete loop budget intended for a lexicographic
first-return certificate.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The first `k` shortcut inputs are all odd. -/
def AllOddPrefix (k n : ℕ) : Prop :=
  ∀ j : ℕ, j < k → iterate j n % 2 = 1

/-- Removing the first odd step preserves an all-odd prefix of one smaller
length. -/
theorem allOddPrefix_tail {k n : ℕ}
    (h : AllOddPrefix (k + 1) n) : AllOddPrefix k (step n) := by
  intro j hj
  have hnext := h (j + 1) (by omega)
  simpa [iterate] using hnext

/-- Exact scaled identity along an all-odd block. -/
theorem oddRun_scaled (k n : ℕ) (hodd : AllOddPrefix k n) :
    2 ^ k * (iterate k n + 1) = 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero =>
      simp [iterate]
  | succ k ih =>
      have hnodd : n % 2 = 1 := by
        simpa [iterate] using hodd 0 (by omega)
      have htail : AllOddPrefix k (step n) := by
        simpa [Nat.succ_eq_add_one] using
          (allOddPrefix_tail (k := k) (n := n) hodd)
      have hrec := ih (step n) htail
      have hstep0 := two_mul_step_odd n hnodd
      have hstep : 2 * (step n + 1) = 3 * (n + 1) := by omega
      calc
        2 ^ (k + 1) * (iterate (k + 1) n + 1) =
            2 * (2 ^ k * (iterate k (step n) + 1)) := by
          simp only [pow_succ, iterate]
          ring
        _ = 2 * (3 ^ k * (step n + 1)) := by rw [hrec]
        _ = 3 ^ k * (2 * (step n + 1)) := by ring
        _ = 3 ^ k * (3 * (n + 1)) := by rw [hstep]
        _ = 3 ^ (k + 1) * (n + 1) := by
          rw [pow_succ]
          ring

/-- An all-odd block of length `k` forces `2^k` to divide `n+1`. -/
theorem pow_two_dvd_add_one_of_allOddPrefix (k n : ℕ)
    (hodd : AllOddPrefix k n) : 2 ^ k ∣ n + 1 := by
  have hscaled := oddRun_scaled k n hodd
  have hdvd : 2 ^ k ∣ 3 ^ k * (n + 1) := by
    refine ⟨iterate k n + 1, ?_⟩
    exact hscaled.symm
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    norm_num
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

/-- The length of an all-odd block is bounded by the two-adic valuation of
`n+1`. -/
theorem allOddPrefix_length_le_padicValNat (k n : ℕ)
    (hodd : AllOddPrefix k n) :
    k ≤ padicValNat 2 (n + 1) := by
  apply (padicValNat_dvd_iff_le (p := 2) (by omega : n + 1 ≠ 0)).1
  exact pow_two_dvd_add_one_of_allOddPrefix k n hodd

/-- No positive integer supports an all-odd block longer than its exact
valuation budget. -/
theorem not_allOddPrefix_after_padicValNat (n : ℕ) :
    ¬ AllOddPrefix (padicValNat 2 (n + 1) + 1) n := by
  intro hodd
  have hbound := allOddPrefix_length_le_padicValNat
    (padicValNat 2 (n + 1) + 1) n hodd
  omega

end AttackOnCollatz
