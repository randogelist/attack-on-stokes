import Mathlib

/-!
# Degree of the numerator of a discrete difference

Clearing the denominator in the difference of the terms X^d / X^N
and (X+1)^d / (X+1)^N gives the polynomial below. The degree N+d
terms cancel. When d < N the next coefficient is the positive integer
N−d, including the endpoint d = 0.
-/

noncomputable section
namespace BKQ

open Polynomial

def differenceNumerator (N d : ℕ) : Polynomial ℤ :=
  X ^ d * (X + 1) ^ N - (X + 1) ^ d * X ^ N

private theorem difference_coeff_at (N d m : ℕ) :
    (differenceNumerator N d).coeff m =
      (if d ≤ m then (N.choose (m - d) : ℤ) else 0) -
      (if N ≤ m then (d.choose (m - N) : ℤ) else 0) := by
  rw [differenceNumerator, coeff_sub, coeff_X_pow_mul', coeff_mul_X_pow']
  simp only [coeff_X_add_one_pow]

theorem difference_degree {N d : ℕ} (h : d < N) :
    (differenceNumerator N d).natDegree ≤ N + d - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [difference_coeff_at, if_pos (show d ≤ m by omega), if_pos (show N ≤ m by omega)]
  by_cases he : m = N + d
  · rw [show m - d = N by omega, show m - N = d by omega]
    simp only [Nat.choose_self, sub_self]
  · rw [Nat.choose_eq_zero_of_lt (show N < m - d by omega),
        Nat.choose_eq_zero_of_lt (show d < m - N by omega), sub_self]

theorem difference_coeff {N d : ℕ} (h : d < N) :
    (differenceNumerator N d).coeff (N + d - 1) = ((N - d : ℕ) : ℤ) := by
  rw [difference_coeff_at, if_pos (show d ≤ N + d - 1 by omega),
      show N + d - 1 - d = N - 1 by omega,
      Nat.choose_symm (show 1 ≤ N by omega), Nat.choose_one_right]
  by_cases hd : d = 0
  · rw [if_neg (show ¬ N ≤ N + d - 1 by omega), hd, Nat.sub_zero, sub_zero]
  · rw [if_pos (show N ≤ N + d - 1 by omega),
        show N + d - 1 - N = d - 1 by omega,
        Nat.choose_symm (show 1 ≤ d by omega), Nat.choose_one_right, Nat.cast_sub h.le]

theorem difference_natDegree {N d : ℕ} (h : d < N) :
    (differenceNumerator N d).natDegree = N + d - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (difference_degree h)
  rw [difference_coeff h]
  omega

end BKQ
end
