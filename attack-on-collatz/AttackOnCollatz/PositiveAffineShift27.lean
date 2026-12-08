import AttackOnCollatz.ReturnRuleDichotomy27

/-!
# Positivity of expanding dyadic affine shifts

The canonical depth-`k` affine prefix satisfies

    A * n + C = D * T^k(n),

with `A = 3^oddCount`, `D = 2^k`, and `C = prefixShift`.
The existing weighted lower bound gives `A*n <= D*T^k(n)`.  This module
proves the inequality is strict as soon as the prefix contains an odd step.
A positive-depth expanding rule `D <= A` must contain an odd step, because
otherwise `A = 1 < 2^k = D`.  Hence every expanding canonical rule has
`prefixShift > 0`, and all of its fixed-point defects are nonzero.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The weighted affine lower bound is strict when the prefix contains at
least one odd shortcut input. -/
theorem weighted_iterate_lower_strict_of_oddCount_pos (k n : ℕ)
    (hodd : 0 < oddCount k n) :
    prefixNumerator k n * n <
      prefixDenominator k * iterate k n := by
  induction k generalizing n with
  | zero =>
      simp [oddCount] at hodd
  | succ k ih =>
      by_cases he : n % 2 = 0
      · have hn1 : ¬ n % 2 = 1 := by omega
        have hoddTail : 0 < oddCount k (step n) := by
          simpa [oddCount, hn1] using hodd
        have hrec :
            3 ^ oddCount k (step n) * step n <
              2 ^ k * iterate k (step n) := by
          simpa [prefixNumerator, prefixDenominator] using
            ih (step n) hoddTail
        have htwostep : 2 * step n = n :=
          two_mul_step_even n he
        simp only [prefixNumerator, prefixDenominator, oddCount,
          if_neg hn1, Nat.zero_add, iterate, pow_succ]
        calc
          3 ^ oddCount k (step n) * n =
              2 * (3 ^ oddCount k (step n) * step n) := by
            rw [← htwostep]
            ring
          _ < 2 * (2 ^ k * iterate k (step n)) :=
            (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hrec
          _ = (2 ^ k * 2) * iterate k (step n) := by ring
      · have ho : n % 2 = 1 := by omega
        have hrec :
            3 ^ oddCount k (step n) * step n ≤
              2 ^ k * iterate k (step n) := by
          simpa [prefixNumerator, prefixDenominator] using
            weighted_iterate_lower k (step n)
        have htwostep : 2 * step n = 3 * n + 1 :=
          two_mul_step_odd n ho
        have hstrict : 3 * n < 2 * step n := by omega
        simp only [prefixNumerator, prefixDenominator, oddCount,
          if_pos ho, iterate]
        rw [show 1 + oddCount k (step n) =
          oddCount k (step n) + 1 by omega]
        simp only [pow_succ]
        calc
          (3 ^ oddCount k (step n) * 3) * n =
              3 ^ oddCount k (step n) * (3 * n) := by ring
          _ < 3 ^ oddCount k (step n) * (2 * step n) :=
            (Nat.mul_lt_mul_left
              (by positivity : 0 < 3 ^ oddCount k (step n))).2 hstrict
          _ = 2 * (3 ^ oddCount k (step n) * step n) := by ring
          _ ≤ 2 * (2 ^ k * iterate k (step n)) :=
            Nat.mul_le_mul_left 2 hrec
          _ = (2 ^ k * 2) * iterate k (step n) := by ring

/-- A positive-depth expanding canonical prefix contains at least one odd
shortcut input. -/
theorem oddCount_pos_of_prefix_expanding {k r : ℕ}
    (hk : 0 < k)
    (hExpand : prefixDenominator k ≤ prefixNumerator k r) :
    0 < oddCount k r := by
  by_contra hnot
  have hzero : oddCount k r = 0 := Nat.eq_zero_of_not_pos hnot
  have hden : 1 < prefixDenominator k := by
    unfold prefixDenominator
    exact Nat.one_lt_pow (Nat.ne_of_gt hk) (by norm_num)
  have hnum : prefixNumerator k r = 1 := by
    simp [prefixNumerator, hzero]
  rw [hnum] at hExpand
  omega

/-- Every positive-depth expanding canonical prefix has strictly positive
translation. -/
theorem prefixShift_pos_of_expanding {k r : ℕ}
    (hk : 0 < k)
    (hExpand : prefixDenominator k ≤ prefixNumerator k r) :
    0 < prefixShift k r := by
  have hstrict := weighted_iterate_lower_strict_of_oddCount_pos k r
    (oddCount_pos_of_prefix_expanding hk hExpand)
  have hspec := prefixShift_spec k r
  omega

/-- Positive shift makes every fixed-point defect of an expanding canonical
rule strictly positive. -/
theorem prefixExpansionDefect_pos_of_expanding {k r : ℕ}
    (hk : 0 < k)
    (hExpand : prefixDenominator k ≤ prefixNumerator k r)
    (n : ℕ) :
    0 < prefixExpansionDefect k r n := by
  have hshift := prefixShift_pos_of_expanding hk hExpand
  unfold prefixExpansionDefect expansionDefect
  omega

/-- Nonvanishing form used by the defect-valuation descent theorem. -/
theorem prefixExpansionDefect_ne_zero_of_expanding {k r : ℕ}
    (hk : 0 < k)
    (hExpand : prefixDenominator k ≤ prefixNumerator k r)
    (n : ℕ) :
    prefixExpansionDefect k r n ≠ 0 :=
  ne_of_gt (prefixExpansionDefect_pos_of_expanding hk hExpand n)

end AttackOnCollatz
