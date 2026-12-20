import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Finite rational polynomial moment certificates

An arbitrary rational moment sequence defines a rational linear functional on
polynomials. Its value on a shifted square is exactly a finite Hankel quadratic
form. The finite-vector value and its reduced numerator are computable from the
supplied moments and coefficients; their definitions do not use polynomial
operations or classical choice.

The polynomial-facing definitions use Mathlib's abstract polynomial interface
and are marked `noncomputable`. The proved identities connect them to the finite
rational certificate core. No analytic moment representation, positivity, or
irrationality assumption is introduced here.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace Zeta7Spine.PolynomialMomentFunctional

/-- The exact rational quadratic-form value of a finite coefficient vector. -/
def quadraticValue {n : ℕ} (m : ℕ → ℚ) (ε : ℕ) (c : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ l : Fin n, c i * c l * m (i.val + l.val + ε)

/-- The reduced integer numerator is a finite sign-certificate payload. -/
def quadraticNumerator {n : ℕ} (m : ℕ → ℚ) (ε : ℕ) (c : Fin n → ℚ) : ℤ :=
  (quadraticValue m ε c).num

/-- Integer coefficient vectors are evaluated after their exact rational cast. -/
def integerQuadraticValue {n : ℕ} (m : ℕ → ℚ) (ε : ℕ) (c : Fin n → ℤ) : ℚ :=
  quadraticValue m ε (fun i => (c i : ℚ))

/-- Integer-coefficient version of the reduced numerator certificate. -/
def integerQuadraticNumerator {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) : ℤ :=
  (integerQuadraticValue m ε c).num

theorem quadraticValue_den_pos {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) : 0 < (quadraticValue m ε c).den :=
  Rat.den_pos _

theorem quadraticValue_num_div_den {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    (quadraticNumerator m ε c : ℚ) / (quadraticValue m ε c).den =
      quadraticValue m ε c :=
  Rat.num_div_den _

theorem quadraticNumerator_nonpos_iff {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    quadraticNumerator m ε c ≤ 0 ↔ quadraticValue m ε c ≤ 0 :=
  Rat.num_nonpos

theorem quadraticNumerator_neg_iff {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    quadraticNumerator m ε c < 0 ↔ quadraticValue m ε c < 0 :=
  Rat.num_neg

theorem integerQuadraticNumerator_nonpos_iff {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) :
    integerQuadraticNumerator m ε c ≤ 0 ↔ integerQuadraticValue m ε c ≤ 0 :=
  Rat.num_nonpos

theorem integerQuadraticNumerator_neg_iff {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) :
    integerQuadraticNumerator m ε c < 0 ↔ integerQuadraticValue m ε c < 0 :=
  Rat.num_neg

/-- The rational moment functional, with its finite coefficient-sum definition. -/
noncomputable def momentFunctional (m : ℕ → ℚ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun P := P.sum (fun n a => a * m n)
  map_add' P Q :=
    Polynomial.sum_add_index P Q _ (fun n => zero_mul (m n))
      (fun n a b => add_mul a b (m n))
  map_smul' r P := by
    change (r • P).sum (fun n a => a * m n) =
      r * P.sum (fun n a => a * m n)
    rw [Polynomial.sum_smul_index P r _ (fun n => zero_mul (m n))]
    simp only [Polynomial.sum_def, Finset.mul_sum, mul_assoc]

theorem momentFunctional_apply (m : ℕ → ℚ) (P : ℚ[X]) :
    momentFunctional m P = ∑ n ∈ P.support, P.coeff n * m n :=
  rfl

@[simp]
theorem momentFunctional_zero (m : ℕ → ℚ) : momentFunctional m 0 = 0 :=
  (momentFunctional m).map_zero

theorem momentFunctional_add (m : ℕ → ℚ) (P Q : ℚ[X]) :
    momentFunctional m (P + Q) = momentFunctional m P + momentFunctional m Q :=
  (momentFunctional m).map_add P Q

theorem momentFunctional_smul (m : ℕ → ℚ) (a : ℚ) (P : ℚ[X]) :
    momentFunctional m (a • P) = a * momentFunctional m P :=
  (momentFunctional m).map_smul a P

@[simp]
theorem momentFunctional_monomial (m : ℕ → ℚ) (e : ℕ) (a : ℚ) :
    momentFunctional m (Polynomial.monomial e a) = a * m e :=
  Polynomial.sum_monomial_index a (fun n b => b * m n) (zero_mul (m e))

theorem momentFunctional_C_mul_X_pow (m : ℕ → ℚ) (a : ℚ) (e : ℕ) :
    momentFunctional m (C a * X ^ e) = a * m e := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, momentFunctional_monomial]

@[simp]
theorem momentFunctional_X_pow (m : ℕ → ℚ) (e : ℕ) :
    momentFunctional m (X ^ e) = m e := by
  rw [Polynomial.X_pow_eq_monomial, momentFunctional_monomial, one_mul]

/-- A finite rational coefficient vector as a polynomial. -/
noncomputable def coefficientPolynomial {n : ℕ} (c : Fin n → ℚ) : ℚ[X] :=
  ∑ i : Fin n, C (c i) * X ^ i.val

/-- An integer coefficient vector, represented in the rational polynomial ring. -/
noncomputable def integerCoefficientPolynomial {n : ℕ} (c : Fin n → ℤ) : ℚ[X] :=
  coefficientPolynomial (fun i => (c i : ℚ))

@[simp]
theorem coefficientPolynomial_coeff {n : ℕ} (c : Fin n → ℚ) (i : Fin n) :
    (coefficientPolynomial c).coeff i.val = c i := by
  classical
  simp only [coefficientPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [hval]
  · simp

theorem coefficientPolynomial_ne_zero {n : ℕ} (c : Fin n → ℚ)
    (hc : ∃ i, c i ≠ 0) : coefficientPolynomial c ≠ 0 := by
  rcases hc with ⟨i, hi⟩
  intro hzero
  apply hi
  rw [← coefficientPolynomial_coeff c i, hzero, Polynomial.coeff_zero]

/-- The bilinear finite-sum identity, also allowing different vector lengths. -/
theorem momentFunctional_shifted_product {n r : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) (d : Fin r → ℚ) :
    momentFunctional m (X ^ ε * (coefficientPolynomial c * coefficientPolynomial d)) =
      ∑ i : Fin n, ∑ l : Fin r, c i * d l * m (i.val + l.val + ε) := by
  simp only [coefficientPolynomial, Finset.sum_mul, Finset.mul_sum,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial,
    Polynomial.X_pow_mul_monomial, map_sum, momentFunctional_monomial]
  rw [Finset.sum_comm]

/-- Exact conversion of a shifted polynomial square into a rational Hankel form. -/
theorem momentFunctional_shifted_square {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    momentFunctional m (X ^ ε * (coefficientPolynomial c) ^ 2) =
      quadraticValue m ε c := by
  simpa only [pow_two, quadraticValue] using
    momentFunctional_shifted_product m ε c c

theorem momentFunctional_integer_shifted_square {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) :
    momentFunctional m (X ^ ε * (integerCoefficientPolynomial c) ^ 2) =
      integerQuadraticValue m ε c :=
  momentFunctional_shifted_square m ε (fun i => (c i : ℚ))

/-- A nonpositive integer numerator is exactly a nonpositive square-test value. -/
theorem quadraticNumerator_nonpos_iff_moment {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    quadraticNumerator m ε c ≤ 0 ↔
      momentFunctional m (X ^ ε * (coefficientPolynomial c) ^ 2) ≤ 0 := by
  rw [momentFunctional_shifted_square, quadraticNumerator_nonpos_iff]

theorem quadraticNumerator_neg_iff_moment {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℚ) :
    quadraticNumerator m ε c < 0 ↔
      momentFunctional m (X ^ ε * (coefficientPolynomial c) ^ 2) < 0 := by
  rw [momentFunctional_shifted_square, quadraticNumerator_neg_iff]

theorem integerQuadraticNumerator_nonpos_iff_moment {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) :
    integerQuadraticNumerator m ε c ≤ 0 ↔
      momentFunctional m (X ^ ε * (integerCoefficientPolynomial c) ^ 2) ≤ 0 := by
  rw [momentFunctional_integer_shifted_square, integerQuadraticNumerator_nonpos_iff]

theorem integerQuadraticNumerator_neg_iff_moment {n : ℕ} (m : ℕ → ℚ) (ε : ℕ)
    (c : Fin n → ℤ) :
    integerQuadraticNumerator m ε c < 0 ↔
      momentFunctional m (X ^ ε * (integerCoefficientPolynomial c) ^ 2) < 0 := by
  rw [momentFunctional_integer_shifted_square, integerQuadraticNumerator_neg_iff]

end Zeta7Spine.PolynomialMomentFunctional
