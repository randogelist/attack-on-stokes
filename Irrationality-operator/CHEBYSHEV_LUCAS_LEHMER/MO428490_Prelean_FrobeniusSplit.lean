import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_QuadraticUnit
import Mathlib.FieldTheory.Finite.Basic

/-!
MO-428490 split-discriminant Frobenius pre-Lean bridge.
Given a square root s of c²-4 in the finite base field, this candidate
shows that both explicit quadratic roots lie in the base-field image.
The selected traceUnit is one of those roots, hence Frobenius fixes it.
Static candidate only; not compiled by Leaner-04.
-/

noncomputable section

open Polynomial

namespace OMA.MO428490_Prelean_FrobeniusSplit

variable {K : Type*} [Field K] [Fintype K] [NeZero (2 : K)]

open OMA.MO428490_Prelean_QuadraticUnit

/-- The two quadratic-formula roots, mapped to the algebraic closure. -/
def splitRootPlus (c s : K) : AlgebraicClosure K :=
  (algebraMap K (AlgebraicClosure K) c +
    algebraMap K (AlgebraicClosure K) s) / 2

def splitRootMinus (c s : K) : AlgebraicClosure K :=
  (algebraMap K (AlgebraicClosure K) c -
    algebraMap K (AlgebraicClosure K) s) / 2

/-- Their sum is the embedded trace parameter. -/
theorem splitRoot_sum (c s : K) :
    splitRootPlus c s + splitRootMinus c s =
      algebraMap K (AlgebraicClosure K) c := by
  have h2 : (2 : AlgebraicClosure K) ≠ 0 := by
    exact map_ne_zero (algebraMap K (AlgebraicClosure K)) (NeZero.ne _)
  simp [splitRootPlus, splitRootMinus]
  field_simp [h2]
  ring

/-- A square discriminant makes the two explicit roots reciprocal. -/
theorem splitRoot_product (c s : K) (hs : s^2 = c^2 - 4) :
    splitRootPlus c s * splitRootMinus c s = 1 := by
  have h2 : (2 : AlgebraicClosure K) ≠ 0 := by
    exact map_ne_zero (algebraMap K (AlgebraicClosure K)) (NeZero.ne _)
  have hs' :
      (algebraMap K (AlgebraicClosure K) s)^2 =
        (algebraMap K (AlgebraicClosure K) c)^2 - 4 := by
    have h := congrArg (algebraMap K (AlgebraicClosure K)) hs
    simpa [map_sub, map_pow] using h
  simp [splitRootPlus, splitRootMinus]
  field_simp [h2]
  nlinarith [hs']

/-- The trace polynomial factors over the base-field root pair. -/
theorem tracePolynomial_factor_of_discriminant_square
    (c s : K) (hs : s^2 = c^2 - 4) :
    tracePolynomial (K := K) c =
      (X - C (splitRootPlus c s)) *
        (X - C (splitRootMinus c s)) := by
  have hsum := splitRoot_sum c s
  have hprod := splitRoot_product c s hs
  simp only [tracePolynomial]
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

/-- The selected algebraic trace unit is one of the two split roots. -/
theorem traceUnit_eq_splitRoot_or
    (c s : K) (hs : s^2 = c^2 - 4) :
    traceUnit c = splitRootPlus c s ∨
      traceUnit c = splitRootMinus c s := by
  have hroot := traceUnit_isRoot (K := K) c
  rw [tracePolynomial_factor_of_discriminant_square c s hs] at hroot
  have heval :
      (traceUnit c - splitRootPlus c s) *
        (traceUnit c - splitRootMinus c s) = 0 := by
    simpa [Polynomial.IsRoot] using hroot
  rcases mul_eq_zero.mp heval with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Frobenius fixes either explicit split root because both are embedded
from the finite base field. -/
theorem frobenius_fixes_split_roots (c s : K) :
    let φ := FiniteField.frobeniusAlgHom K (AlgebraicClosure K)
    φ (splitRootPlus c s) = splitRootPlus c s ∧
      φ (splitRootMinus c s) = splitRootMinus c s := by
  let φ := FiniteField.frobeniusAlgHom K (AlgebraicClosure K)
  constructor <;>
    simp [splitRootPlus, splitRootMinus, φ, AlgHom.commutes]

/-- In the split-discriminant branch, Frobenius fixes the selected
quadratic trace unit. -/
theorem frobenius_fixes_traceUnit_of_discriminant_square
    (c s : K) (hs : s^2 = c^2 - 4) :
    let φ := FiniteField.frobeniusAlgHom K (AlgebraicClosure K)
    φ (traceUnit c) = traceUnit c := by
  let φ := FiniteField.frobeniusAlgHom K (AlgebraicClosure K)
  rcases traceUnit_eq_splitRoot_or c s hs with hroot | hroot
  · rw [hroot]
    exact (frobenius_fixes_split_roots (K := K) c s).1
  · rw [hroot]
    exact (frobenius_fixes_split_roots (K := K) c s).2

/-- A square discriminant in the base field is enough to force
Frobenius to fix the selected trace unit. -/
theorem frobenius_fixes_traceUnit_of_isSquare_discriminant
    (c : K) (hD : IsSquare (c^2 - 4)) :
    let φ := FiniteField.frobeniusAlgHom K (AlgebraicClosure K)
    φ (traceUnit c) = traceUnit c := by
  rcases hD.exists_sq with ⟨s, hs⟩
  exact frobenius_fixes_traceUnit_of_discriminant_square c s hs.symm

/-- In the square-discriminant branch, Frobenius fixes the
selected trace unit, giving the q−1 order bound. -/
theorem traceUnit_order_dvd_card_sub_one_of_isSquare
    (c : K) (hD : IsSquare (c^2 - 4)) :
    orderOf (traceUnit c) ∣ Fintype.card K - 1 := by
  have hfix :=
    frobenius_fixes_traceUnit_of_isSquare_discriminant (K := K) c hD
  have hq : (traceUnit c) ^ Fintype.card K = traceUnit c := by
    simpa only [FiniteField.coe_frobeniusAlgHom] using hfix
  have ht := traceUnit_ne_zero (K := K) c
  have hcard : 1 ≤ Fintype.card K := Fintype.card_pos
  have hpow : (traceUnit c) ^ (Fintype.card K - 1) = 1 := by
    have hmul :
        (traceUnit c) ^ (Fintype.card K - 1) * traceUnit c =
          1 * traceUnit c := by
      rw [← pow_succ, Nat.sub_add_cancel hcard, hq]
    exact mul_right_cancel₀ ht hmul
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

end OMA.MO428490_Prelean_FrobeniusSplit
