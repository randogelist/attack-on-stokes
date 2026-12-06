import Zeta7Spine.AffineMomentDeterminant
import Zeta7Spine.PolynomialMomentFunctional
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Ring

/-!
# Actual affine-moment certificates and an exact one-pole seed

This bridge instantiates the finite rational certificate core with the actual
Bernoulli/residue affine moments. The number of coefficients is independent of
the number of poles. Thus a fixed pole family can be tested at any finite
polynomial degree.

The definitions inherit the abstract polynomial layer's `noncomputable`
interface. Once the required finite rational moment table is supplied, the
quadratic value and reduced numerator are the computable E10 operations.

For a single pole, the constant and first moments are derived by polynomial
division identities. The literal pole-2, parameter-1, constant-polynomial seed
has value `-5/12` and reduced numerator `-5`. This is a finite algebraic
certificate; its analytic interpretation is a separate bridge. No integral
realization, positivity at zeta seven, or irrationality theorem is assumed or
proved here.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial
open Zeta7Spine.AffineMomentDeterminant
open Zeta7Spine.PolynomialMomentFunctional

namespace Zeta7Spine.ActualMomentCertificate

/-- The actual rational affine moment sequence at a rational parameter. -/
noncomputable def actualMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) (s : ℕ) : ℚ :=
  momentIntercept W poles s + q * momentSlope W poles s

/-- The coefficientwise functional of the actual rational affine moments. -/
noncomputable def actualMomentFunctional {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  momentFunctional (actualMoment W poles q)

/-- Exact finite certificate value; coefficient length `n` need not equal pole count `h`. -/
noncomputable def certificateValue {h n : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) : ℚ :=
  quadraticValue (actualMoment W poles q) ε c

/-- Reduced numerator of the actual finite certificate value. -/
noncomputable def certificateNumerator {h n : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) : ℤ :=
  quadraticNumerator (actualMoment W poles q) ε c

/-- Integer-vector specialization of the same actual moment table. -/
noncomputable def integerCertificateValue {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℤ) : ℚ :=
  certificateValue W poles q ε (fun i => (c i : ℚ))

/-- Integer-vector specialization of the reduced numerator. -/
noncomputable def integerCertificateNumerator {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℤ) : ℤ :=
  certificateNumerator W poles q ε (fun i => (c i : ℚ))

theorem actualMomentFunctional_apply {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) (P : ℚ[X]) :
    actualMomentFunctional W poles q P =
      ∑ s ∈ P.support, P.coeff s *
        (momentIntercept W poles s + q * momentSlope W poles s) :=
  rfl

theorem actualMomentFunctional_X_pow {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (q : ℚ) (s : ℕ) :
    actualMomentFunctional W poles q (X ^ s) = actualMoment W poles q s :=
  momentFunctional_X_pow (actualMoment W poles q) s

theorem actualMomentFunctional_shifted_square {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) :
    actualMomentFunctional W poles q (X ^ ε * (coefficientPolynomial c) ^ 2) =
      certificateValue W poles q ε c :=
  momentFunctional_shifted_square (actualMoment W poles q) ε c

theorem actualMomentFunctional_integer_shifted_square {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℤ) :
    actualMomentFunctional W poles q (X ^ ε * (integerCoefficientPolynomial c) ^ 2) =
      integerCertificateValue W poles q ε c :=
  actualMomentFunctional_shifted_square W poles q ε (fun i => (c i : ℚ))

theorem certificateNumerator_nonpos_iff {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) :
    certificateNumerator W poles q ε c ≤ 0 ↔ certificateValue W poles q ε c ≤ 0 :=
  quadraticNumerator_nonpos_iff (actualMoment W poles q) ε c

theorem certificateNumerator_neg_iff {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) :
    certificateNumerator W poles q ε c < 0 ↔ certificateValue W poles q ε c < 0 :=
  quadraticNumerator_neg_iff (actualMoment W poles q) ε c

theorem certificateNumerator_nonpos_iff_moment {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) :
    certificateNumerator W poles q ε c ≤ 0 ↔
      actualMomentFunctional W poles q (X ^ ε * (coefficientPolynomial c) ^ 2) ≤ 0 :=
  quadraticNumerator_nonpos_iff_moment (actualMoment W poles q) ε c

theorem certificateNumerator_neg_iff_moment {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℚ) :
    certificateNumerator W poles q ε c < 0 ↔
      actualMomentFunctional W poles q (X ^ ε * (coefficientPolynomial c) ^ 2) < 0 :=
  quadraticNumerator_neg_iff_moment (actualMoment W poles q) ε c

theorem integerCertificateNumerator_nonpos_iff_moment {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℤ) :
    integerCertificateNumerator W poles q ε c ≤ 0 ↔
      actualMomentFunctional W poles q (X ^ ε * (integerCoefficientPolynomial c) ^ 2) ≤ 0 :=
  certificateNumerator_nonpos_iff_moment W poles q ε (fun i => (c i : ℚ))

theorem integerCertificateNumerator_neg_iff_moment {h n : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) (c : Fin n → ℤ) :
    integerCertificateNumerator W poles q ε c < 0 ↔
      actualMomentFunctional W poles q (X ^ ε * (integerCoefficientPolynomial c) ^ 2) < 0 :=
  certificateNumerator_neg_iff_moment W poles q ε (fun i => (c i : ℚ))

/-- A one-pole family, usable with coefficient vectors of arbitrary finite length. -/
def singlePole (j : ℕ) : Fin 1 → ℕ := fun _ => j

theorem singlePole_hypotheses (j : ℕ) (hj : 0 < j) :
    PoleHypotheses (singlePole j) where
  positive := fun _ => hj
  injective := fun a b _ => Subsingleton.elim a b

theorem polePolynomial_singlePole (j : ℕ) :
    polePolynomial (singlePole j) = X + C ((j : ℚ) ^ (2 : ℕ)) := by
  simp only [polePolynomial, Fin.prod_univ_one, singlePole]

theorem residueDenominator_singlePole (j : ℕ) (i : Fin 1) :
    residueDenominator (singlePole j) i = 1 := by
  have herase : (Finset.univ : Finset (Fin 1)).erase i = ∅ := by
    apply Finset.ext
    intro l
    have hli : l = i := Subsingleton.elim _ _
    simp [hli]
  simp only [residueDenominator, herase, Finset.prod_empty]

theorem residue_singlePole (j s : ℕ) (i : Fin 1) :
    residue (1 : ℚ[X]) (singlePole j) s i = (-((j : ℚ) ^ (2 : ℕ))) ^ s := by
  rw [residue, residueDenominator_singlePole]
  simp only [singlePole, div_one, one_mul,
    Polynomial.eval_pow, Polynomial.eval_X]

private theorem one_divByMonic_X_add_C (a : ℚ) :
    (1 : ℚ[X]) /ₘ (X + C a) = 0 := by
  apply (Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_add_C a)).2
  rw [Polynomial.degree_one, Polynomial.degree_X_add_C]
  exact WithBot.coe_lt_coe.mpr (show (0 : ℕ) < 1 from zero_lt_one)

private theorem X_divByMonic_X_add_C (a : ℚ) :
    (X : ℚ[X]) /ₘ (X + C a) = 1 := by
  refine (Polynomial.div_modByMonic_unique (1 : ℚ[X]) (C (-a))
    (Polynomial.monic_X_add_C a) ⟨?_, ?_⟩).1
  · simp only [Polynomial.C_neg, mul_one]
    ring
  · rw [Polynomial.degree_X_add_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le
      (WithBot.coe_lt_coe.mpr (show (0 : ℕ) < 1 from zero_lt_one))

theorem quotientMoment_singlePole_zero (j : ℕ) :
    quotientMoment (1 : ℚ[X]) (singlePole j) 0 = 0 := by
  simp only [quotientMoment, pow_zero, mul_one, polePolynomial_singlePole]
  exact one_divByMonic_X_add_C _

theorem quotientMoment_singlePole_one (j : ℕ) :
    quotientMoment (1 : ℚ[X]) (singlePole j) 1 = 1 := by
  simp only [quotientMoment, pow_one, one_mul, polePolynomial_singlePole]
  exact X_divByMonic_X_add_C _

private theorem polynomialMoment_zero : polynomialMoment (0 : ℚ[X]) = 0 := by
  change momentFunctional monomialMoment 0 = 0
  exact momentFunctional_zero _

private theorem monomialMoment_zero : monomialMoment 0 = (7 : ℚ) / 12 := by
  norm_num [monomialMoment, Nat.choose]

private theorem polynomialMoment_one : polynomialMoment (1 : ℚ[X]) = (7 : ℚ) / 12 := by
  change momentFunctional monomialMoment 1 = (7 : ℚ) / 12
  calc
    momentFunctional monomialMoment 1 = monomialMoment 0 := by
      simpa only [pow_zero] using momentFunctional_X_pow monomialMoment 0
    _ = (7 : ℚ) / 12 := monomialMoment_zero

/-- The one-pole residue formula at every moment index. -/
theorem singlePole_moment (j : ℕ) (q : ℚ) (s : ℕ) :
    actualMoment (1 : ℚ[X]) (singlePole j) q s =
      polynomialMoment (quotientMoment (1 : ℚ[X]) (singlePole j) s) +
        (-((j : ℚ) ^ (2 : ℕ))) ^ s *
          ((j : ℚ) ^ (6 : ℕ) * (q - harmonicSeven j) +
            (1 : ℚ) / (2 * (j : ℚ)) - (1 : ℚ) / 6) := by
  simp only [actualMoment, momentIntercept, momentSlope, Fin.sum_univ_one,
    residue_singlePole]
  simp only [singlePole]
  ring

/-- The constant one-pole moment, valid algebraically for every natural pole. -/
theorem singlePole_moment_zero (j : ℕ) (q : ℚ) :
    actualMoment (1 : ℚ[X]) (singlePole j) q 0 =
      (j : ℚ) ^ (6 : ℕ) * (q - harmonicSeven j) +
        (1 : ℚ) / (2 * (j : ℚ)) - (1 : ℚ) / 6 := by
  rw [singlePole_moment j q 0, quotientMoment_singlePole_zero, polynomialMoment_zero]
  simp only [pow_zero, one_mul, zero_add]

/-- The first one-pole moment from `t/(t+j²) = 1 - j²/(t+j²)`. -/
theorem singlePole_moment_one (j : ℕ) (q : ℚ) :
    actualMoment (1 : ℚ[X]) (singlePole j) q 1 =
      (7 : ℚ) / 12 - (j : ℚ) ^ (2 : ℕ) *
        actualMoment (1 : ℚ[X]) (singlePole j) q 0 := by
  rw [singlePole_moment j q 1, quotientMoment_singlePole_one, polynomialMoment_one,
    singlePole_moment_zero]
  simp only [pow_one]
  ring

/-- The exact constant moment at pole two, with the finite harmonic sum evaluated symbolically. -/
theorem poleTwo_moment_zero (q : ℚ) :
    actualMoment (1 : ℚ[X]) (singlePole 2) q 0 =
      64 * (q - (129 : ℚ) / 128) + (1 : ℚ) / 12 := by
  rw [singlePole_moment_zero]
  norm_num [harmonicSeven, Finset.sum_range_succ] <;> ring

/-- The coefficient vector of the constant polynomial one. -/
def unitCoefficients : Fin 1 → ℚ := fun _ => 1

theorem unitCoefficients_nonzero : ∃ i : Fin 1, unitCoefficients i ≠ 0 :=
  ⟨0, one_ne_zero⟩

theorem coefficientPolynomial_unitCoefficients :
    coefficientPolynomial unitCoefficients = (1 : ℚ[X]) := by
  simp [coefficientPolynomial, unitCoefficients, Fin.sum_univ_one]

theorem certificateValue_unitCoefficients {h : ℕ} (W : ℚ[X])
    (poles : Fin h → ℕ) (q : ℚ) (ε : ℕ) :
    certificateValue W poles q ε unitCoefficients = actualMoment W poles q ε := by
  simp [certificateValue, quadraticValue, unitCoefficients, Fin.sum_univ_one]

/-- The literal rational seed: numerator one, pole two, parameter one, and constant test. -/
noncomputable def poleTwoSeedValue : ℚ :=
  certificateValue (1 : ℚ[X]) (singlePole 2) 1 0 unitCoefficients

/-- The exact reduced numerator payload of the literal seed. -/
noncomputable def poleTwoSeedNumerator : ℤ :=
  certificateNumerator (1 : ℚ[X]) (singlePole 2) 1 0 unitCoefficients

theorem poleTwoSeedValue_eq : poleTwoSeedValue = -(5 : ℚ) / 12 := by
  rw [poleTwoSeedValue, certificateValue_unitCoefficients, poleTwo_moment_zero]
  norm_num

theorem poleTwoSeedNumerator_eq : poleTwoSeedNumerator = (-5 : ℤ) := by
  change poleTwoSeedValue.num = (-5 : ℤ)
  rw [poleTwoSeedValue_eq]
  norm_num

theorem poleTwoSeedValue_neg : poleTwoSeedValue < 0 := by
  rw [poleTwoSeedValue_eq]
  norm_num

theorem poleTwoSeedNumerator_neg : poleTwoSeedNumerator < 0 := by
  rw [poleTwoSeedNumerator_eq]
  norm_num

theorem poleTwoSeedNumerator_nonpos : poleTwoSeedNumerator ≤ 0 :=
  le_of_lt poleTwoSeedNumerator_neg

end Zeta7Spine.ActualMomentCertificate
