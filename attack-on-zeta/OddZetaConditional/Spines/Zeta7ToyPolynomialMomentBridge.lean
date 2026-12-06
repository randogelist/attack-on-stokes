import OddZetaConditional.Spines.Zeta7ToyPolynomialQuotient
import OddZetaConditional.Spines.Zeta7ToyBernoulliResidue

/-!
# Actual polynomial-part moments of the fixed-q = 13 toy

The moment of an integer polynomial is its finite coefficient sum against
the actual Bernoulli monomial moments. The quotient edge supplies the
coefficients of the actual monic quotient modulo 169, and the Bernoulli
edge supplies integrality of every scaled monomial moment.

For `n : Fin 25`, the 13-multiple of the polynomial-part moment of
`toyQ n.val` has exactly `reducedMoment n.val` as its residue. The final
matrix readout applies this result to indices `i.val + j.val`.

Only the polynomial part is included here. The rational pole terms and
a common integral matrix lift remain separate bridges.

PREPARED_SOURCE: no native elaboration result is attached to this file.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta7ToyPolynomialMomentBridge

open scoped BigOperators
open Polynomial Zeta7ToyPolynomialQuotient Zeta7ToyBernoulliResidue
  Zeta7ThirteenHankel

private instance thirteenPrime : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The actual polynomial moment, with every coefficient through the degree included. -/
def polynomialMoment (P : ℤ[X]) : ℚ :=
  ∑ e ∈ Finset.range (P.natDegree + 1),
    (P.coeff e : ℚ) * monomialMoment e

/-- The corresponding finite sum of reductions of the scaled monomial moments. -/
def polynomialResidue13 (P : ℤ[X]) : ZMod 13 :=
  ∑ e ∈ Finset.range (P.natDegree + 1),
    (P.coeff e : ZMod 13) * (((13 : ℚ) * monomialMoment e : ℚ) : ZMod 13)

/-- All integer polynomial moments are integral at 13 after scaling by 13,
and their reduction is the actual coefficient-weighted finite sum. -/
theorem scaled_polynomialMoment_residue (P : ℤ[X]) :
    HasResidue13 ((13 : ℚ) * polynomialMoment P) (polynomialResidue13 P) := by
  have hsum : HasResidue13
      (∑ e ∈ Finset.range (P.natDegree + 1),
        (P.coeff e : ℚ) * ((13 : ℚ) * monomialMoment e))
      (∑ e ∈ Finset.range (P.natDegree + 1),
        (P.coeff e : ZMod 13) *
          (((13 : ℚ) * monomialMoment e : ℚ) : ZMod 13)) := by
    apply hasResidue13_sum
    intro e he
    exact hasResidue13_mul (hasResidue13_intCast (P.coeff e))
      ⟨scaled_monomialMoment_integral e, rfl⟩
  have heq :
      (∑ e ∈ Finset.range (P.natDegree + 1),
        (P.coeff e : ℚ) * ((13 : ℚ) * monomialMoment e)) =
      (13 : ℚ) * polynomialMoment P := by
    unfold polynomialMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [heq] at hsum
  exact hsum

theorem scaled_polynomialMoment_integral (P : ℤ[X]) :
    IntegralAt13 ((13 : ℚ) * polynomialMoment P) :=
  (scaled_polynomialMoment_residue P).1

/-- The actual quotient coefficients agree with a single monomial modulo 13. -/
theorem toyQ_coeff_cast_mod13 (n e : ℕ) :
    ((toyQ n).coeff e : ZMod 13) =
      (((X ^ (65 + n) : ℤ[X]).coeff e : ℤ) : ZMod 13) := by
  have h169 : (169 : ℤ) ∣ (toyQ n - X ^ (65 + n)).coeff e :=
    toyQ_correction_coeff_dvd n e
  have h13 : (13 : ℤ) ∣ (toyQ n - X ^ (65 + n)).coeff e :=
    (by norm_num : (13 : ℤ) ∣ 169).trans h169
  have hz : (((toyQ n - X ^ (65 + n)).coeff e : ℤ) : ZMod 13) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr h13
  apply sub_eq_zero.mp
  simpa only [Polynomial.coeff_sub, Int.cast_sub] using hz

/-- The coefficient residue sum for the actual quotient has one surviving term. -/
theorem toyQ_polynomialResidue13 (n : Fin 25) :
    polynomialResidue13 (toyQ n.val) = (reducedMoment n.val : ZMod 13) := by
  unfold polynomialResidue13
  calc
    _ = ((toyQ n.val).coeff (65 + n.val) : ZMod 13) *
        (((13 : ℚ) * monomialMoment (65 + n.val) : ℚ) : ZMod 13) := by
      apply Finset.sum_eq_single (65 + n.val)
      · intro e he hne
        have hcoeff : ((toyQ n.val).coeff e : ZMod 13) = 0 := by
          simpa only [Polynomial.coeff_X_pow, if_neg hne, Int.cast_zero] using
            toyQ_coeff_cast_mod13 n.val e
        rw [hcoeff, zero_mul]
      · intro hnot
        have hmem : 65 + n.val ∈ Finset.range ((toyQ n.val).natDegree + 1) := by
          apply Finset.mem_range.mpr
          rw [toyQ_natDegree]
          omega
        exact (hnot hmem).elim
    _ = (((13 : ℚ) * monomialMoment (65 + n.val) : ℚ) : ZMod 13) := by
      have hcoeff : ((toyQ n.val).coeff (65 + n.val) : ZMod 13) = 1 := by
        simpa only [Polynomial.coeff_X_pow_self, Int.cast_one] using
          toyQ_coeff_cast_mod13 n.val (65 + n.val)
      rw [hcoeff, one_mul]
    _ = (reducedMoment n.val : ZMod 13) :=
      (scaled_monomialMoment_residue n).2

/-- Concrete polynomial-part reduction, using the actual quotient and
Mathlib's actual Bernoulli numbers, with no supplied moment provider. -/
theorem scaled_toyQ_polynomialMoment_residue (n : Fin 25) :
    HasResidue13 ((13 : ℚ) * polynomialMoment (toyQ n.val))
      (reducedMoment n.val : ZMod 13) := by
  have h := scaled_polynomialMoment_residue (toyQ n.val)
  rw [toyQ_polynomialResidue13 n] at h
  exact h

theorem scaled_toyQ_polynomialMoment_denominator_certificate (n : Fin 25) :
    ∃ d : ℕ, ¬ 13 ∣ d ∧ ∃ a : ℤ,
      (13 : ℚ) * polynomialMoment (toyQ n.val) = (a : ℚ) / d ∧
      (a : ZMod 13) = (d : ZMod 13) * (reducedMoment n.val : ZMod 13) :=
  (scaled_toyQ_polynomialMoment_residue n).denominator_certificate

/-- The actual polynomial part of the thirteen by thirteen moment matrix. -/
def polynomialMomentMatrix : Matrix (Fin 13) (Fin 13) ℚ :=
  fun i j => polynomialMoment (toyQ (i.val + j.val))

/-- Every polynomial-part matrix entry has the required scaled Hankel residue. -/
theorem scaled_polynomialMomentMatrix_entry_residue (i j : Fin 13) :
    HasResidue13 ((13 : ℚ) * polynomialMomentMatrix i j) (reducedMatrix13 i j) := by
  change HasResidue13 ((13 : ℚ) * polynomialMoment (toyQ (i.val + j.val)))
    (reducedMoment (i.val + j.val) : ZMod 13)
  exact scaled_toyQ_polynomialMoment_residue
    ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

end AttackOnZeta.Zeta7ToyPolynomialMomentBridge
