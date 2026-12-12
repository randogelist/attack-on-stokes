import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DifferenceDegree

/-!
Solve the finite-difference problem over ℤ. Each cancellation multiplies
the numerator by the positive pivot N−d. No division in a polynomial
ring and no asymptotic series are needed.
-/

noncomputable section
namespace BKQ
open Polynomial

/-- Numerator of A(x)/x^N − A(x+1)/(x+1)^N. -/
def shiftNumerator (N : ℕ) (A : Polynomial ℤ) : Polynomial ℤ :=
  A * (X + 1)^N - A.comp (X + 1) * X^N

private theorem remove_pivot (N d : ℕ) (hN : 2 ≤ N) (hd : d < N)
    (Q : Polynomial ℤ) (hq : Q.natDegree ≤ N + d - 1) :
    (C ((N - d : ℕ) : ℤ) * Q -
      C (Q.coeff (N + d - 1)) * differenceNumerator N d).natDegree ≤ N + d - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  by_cases he : i = N + d - 1
  · rw [he, difference_coeff hd, mul_comm, sub_self]
  · have hg := difference_degree hd
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show (differenceNumerator N d).natDegree < i by omega)]
    ring

/-- Eliminate r coefficients. The new numerator has degree at most r−1,
and the error has degree at most N−2 after clearing both denominators. -/
theorem solve_shift (N : ℕ) (hN : 2 ≤ N) (r : ℕ) (hr : r ≤ N)
    (Q : Polynomial ℤ) (hq : Q.natDegree ≤ N + r - 2) :
    ∃ (A E : Polynomial ℤ) (D : ℕ), 0 < D ∧ A.natDegree ≤ r - 1 ∧
      E.natDegree ≤ N - 2 ∧ C (D : ℤ) * Q = shiftNumerator N A + E := by
  revert hr Q hq
  induction r with
  | zero =>
    intro hr Q hq
    refine ⟨0, Q, 1, by decide, by simp, by simpa using hq, ?_⟩
    simp [shiftNumerator]
  | succ d ih =>
    intro hr Q hq
    have hd : d < N := by omega
    let a : ℤ := Q.coeff (N + d - 1)
    let R : Polynomial ℤ :=
      C ((N - d : ℕ) : ℤ) * Q - C a * differenceNumerator N d
    have hr' : R.natDegree ≤ N + d - 2 :=
      remove_pivot N d hN hd Q (by omega)
    obtain ⟨A, E, D, hD, hA, hE, hstep⟩ := ih (by omega) R hr'
    let b : ℤ := (D : ℤ) * a
    refine ⟨A + C b * X^d, E, D * (N - d), Nat.mul_pos hD (by omega), ?_, hE, ?_⟩
    · exact (natDegree_add_le _ _).trans
        (max_le (by omega) (by simpa using natDegree_C_mul_X_pow_le b d))
    · have hlin : shiftNumerator N (A + C b * X^d) =
          shiftNumerator N A + C (D : ℤ) * (C a * differenceNumerator N d) := by
        unfold shiftNumerator differenceNumerator b
        rw [add_comp, C_mul_comp, X_pow_comp, map_mul]
        ring
      rw [hlin, Nat.cast_mul, map_mul]
      change C (D : ℤ) * (C ((N - d : ℕ) : ℤ) * Q - C a * differenceNumerator N d) =
        shiftNumerator N A + E at hstep
      linear_combination hstep

/-- Initial numerator of x^(−g) over the common denominator x^N(x+1)^N,
where g = 2m+1 and N = 3m. -/
theorem harmonic_polynomials (m : ℕ) (hm : 1 ≤ m) :
    ∃ (A E : Polynomial ℤ) (D : ℕ), 0 < D ∧ A.natDegree ≤ m ∧
      E.natDegree ≤ 3 * m - 2 ∧
      C (D : ℤ) * (X^(m-1) * (X+1)^(3*m)) = shiftNumerator (3*m) A + E := by
  let Q : Polynomial ℤ := X^(m-1) * (X+1)^(3*m)
  have hq : Q.natDegree ≤ 3*m + (m+1) - 2 := by
    have hx : (X + 1 : Polynomial ℤ).natDegree = 1 := by
      simpa only [map_one] using natDegree_X_add_C (1 : ℤ)
    unfold Q
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow, natDegree_pow, hx, mul_one]
    omega
  simpa only [Nat.add_sub_cancel] using solve_shift (3*m) (by omega) (m+1) (by omega) Q hq

end BKQ
end
