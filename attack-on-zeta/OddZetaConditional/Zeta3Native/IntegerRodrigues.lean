import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Real.Basic

/-!
# Integer coefficients through the Hasse derivative

The normalized Rodrigues derivative is the real image of an integer Hasse
derivative. This supplies its integer coefficients without expanding the
shifted Legendre polynomial into its explicit binomial formula.

The bridge preserves the literal normalization `C (n! : ℝ)⁻¹` and the seed
`X ^ n * (1 - X) ^ n` used by the retained Beukers proof. This module imports
neither that proof nor any analytic or AHVR endpoint.
-/

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace Zeta3Native.IntegerRodrigues

/-- Hasse differentiation commutes with the actual coefficient map from integers to reals. -/
theorem map_hasseDeriv_intCast (n : ℕ) (p : ℤ[X]) :
    (hasseDeriv n p).map (Int.castRingHom ℝ) =
      hasseDeriv n (p.map (Int.castRingHom ℝ)) := by
  ext i
  simp only [coeff_map, hasseDeriv_coeff, map_mul, map_natCast]

/-- The factorial-normalized ordinary derivative is exactly the Hasse derivative. -/
theorem hasseDeriv_eq_normalized_iterate (n : ℕ) (p : ℝ[X]) :
    hasseDeriv n p = C ((n.factorial : ℝ)⁻¹) * derivative^[n] p := by
  have hn : (n.factorial : ℝ) ≠ 0 := by
    simpa only [ne_eq, Nat.cast_eq_zero] using Nat.factorial_ne_zero n
  have hder : derivative^[n] p = C (n.factorial : ℝ) * hasseDeriv n p := by
    have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := n)) p
    change n.factorial • hasseDeriv n p = derivative^[n] p at h
    simpa only [nsmul_eq_mul, C_eq_natCast] using h.symm
  symm
  rw [hder, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul]

/-- The coefficients are integers before any map to the real numbers. -/
def integerPolynomial (n : ℕ) : ℤ[X] :=
  hasseDeriv n (X ^ n * (1 - X) ^ n)

theorem integerPolynomial_natDegree_le (n : ℕ) :
    (integerPolynomial n).natDegree ≤ n := by
  have hX : (X ^ n : ℤ[X]).natDegree ≤ n := by
    simpa only [natDegree_X, mul_one] using
      (natDegree_pow_le (p := (X : ℤ[X])) (n := n))
  have hlin : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    simpa only [natDegree_one, natDegree_X, zero_max] using
      natDegree_sub_le (1 : ℤ[X]) X
  have hpow : ((1 - X) ^ n : ℤ[X]).natDegree ≤ n := by
    simpa only [mul_one] using natDegree_pow_le_of_le n hlin
  have hseed : (X ^ n * (1 - X) ^ n : ℤ[X]).natDegree ≤ n + n :=
    natDegree_mul_le_of_le hX hpow
  calc
    (integerPolynomial n).natDegree ≤
        (X ^ n * (1 - X) ^ n : ℤ[X]).natDegree - n :=
      natDegree_hasseDeriv_le _ n
    _ ≤ (n + n) - n := Nat.sub_le_sub_right hseed n
    _ = n := Nat.add_sub_cancel n n

/-- The integer polynomial maps to the original real Rodrigues expression. -/
theorem integerPolynomial_map (n : ℕ) :
    (integerPolynomial n).map (Int.castRingHom ℝ) =
      C ((n.factorial : ℝ)⁻¹) * derivative^[n] (X ^ n * (1 - X) ^ n : ℝ[X]) := by
  rw [integerPolynomial, map_hasseDeriv_intCast, hasseDeriv_eq_normalized_iterate]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X]

/-- The original normalization has a finite integer-coefficient presentation of degree at most `n`. -/
theorem realRodrigues_eq_sum (n : ℕ) :
    C ((n.factorial : ℝ)⁻¹) * derivative^[n] (X ^ n * (1 - X) ^ n : ℝ[X]) =
      ∑ k ∈ Finset.range (n + 1), ((integerPolynomial n).coeff k : ℝ[X]) * X ^ k := by
  have hsum : integerPolynomial n =
      ∑ k ∈ Finset.range (n + 1), ((integerPolynomial n).coeff k : ℤ[X]) * X ^ k := by
    calc
      integerPolynomial n =
          ∑ k ∈ Finset.range (n + 1), C ((integerPolynomial n).coeff k) * X ^ k :=
        (integerPolynomial n).as_sum_range_C_mul_X_pow'
          (Nat.lt_succ_of_le (integerPolynomial_natDegree_le n))
      _ = ∑ k ∈ Finset.range (n + 1), ((integerPolynomial n).coeff k : ℤ[X]) * X ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun p : ℤ[X] => p * X ^ k)
          (C_eq_intCast ((integerPolynomial n).coeff k))
  calc
    C ((n.factorial : ℝ)⁻¹) * derivative^[n] (X ^ n * (1 - X) ^ n : ℝ[X]) =
        (integerPolynomial n).map (Int.castRingHom ℝ) :=
      (integerPolynomial_map n).symm
    _ = (∑ k ∈ Finset.range (n + 1),
        ((integerPolynomial n).coeff k : ℤ[X]) * X ^ k).map (Int.castRingHom ℝ) :=
      congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℝ)) hsum
    _ = ∑ k ∈ Finset.range (n + 1), ((integerPolynomial n).coeff k : ℝ[X]) * X ^ k := by
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_intCast,
        Polynomial.map_pow, Polynomial.map_X]

end Zeta3Native.IntegerRodrigues
