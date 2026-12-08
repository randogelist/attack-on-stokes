import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.NumberTheory.Bernoulli

/-!
# Finite affine Bernoulli moment determinants for weight seven

This module constructs a rational polynomial from a rational numerator `W`
and a finite list of natural-number poles. All matrix entries are defined by
finite polynomial division, rational residues, Bernoulli numbers, and finite
harmonic sums.

For positive distinct poles, the intended rational-function decomposition is

  `W * t^n / D = quotientMoment + sum_j residue_j / (t + j^2)`.

The polynomial-moment convention is

  `mu(t^n) = (-1)^n * choose(2*n+7, 5) * B_(2*n+2) / 6`,

which is exactly

  `(-1)^n * (2*n+7)! * B_(2*n+2) / (720 * (2*n+2)!)`:

the five falling factors equal `5! * choose(2*n+7, 5)`, and `5!/720 = 1/6`.
Only even-indexed standard Bernoulli numbers occur; the additional sign is
`(-1)^n`, coming from the substitution `t = -z^2`.

The simple-pole convention is

  `mu_X(1/(t+j^2)) = j^6 * (X - H_j^(7)) + 1/(2*j) - 1/6`.

The source proves the determinant's finite degree and evaluation identities.
It does not prove a partial-fraction identity, identify an analytic integral,
or establish positivity at the actual zeta value. These remain separate
construction edges. The definitions are total even for inadmissible poles;
`PoleHypotheses` records the hypotheses for the intended interpretation.

Prepared source is distinct from a native work pass or final certification.
-/

set_option autoImplicit false

noncomputable section

namespace Zeta7Spine.AffineMomentDeterminant

open scoped BigOperators
open Polynomial

/-- Positive distinct poles are the intended input to the simple-pole formula. -/
structure PoleHypotheses {h : ℕ} (poles : Fin h → ℕ) : Prop where
  positive : ∀ j : Fin h, 0 < poles j
  injective : Function.Injective poles

/-- The finite numerator weight with a prescribed multiplicity at each squared root. -/
def weightPolynomial (zeroSet : Finset ℕ) (multiplicity : ℕ) : ℚ[X] :=
  ∏ a ∈ zeroSet, (X + C ((a : ℚ) ^ (2 : ℕ))) ^ multiplicity

/-- The finite seventh harmonic sum, with indices `1, ..., j`. -/
def harmonicSeven (j : ℕ) : ℚ :=
  ∑ m ∈ Finset.range j, (1 : ℚ) / ((m : ℚ) + 1) ^ (7 : ℕ)

/-- The rational polynomial-moment coefficient for the monomial `t^n`. -/
def monomialMoment (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * ((2 * n + 7).choose 5 : ℚ) *
    bernoulli (2 * n + 2) / 6

/-- Apply the finite Bernoulli moment formula coefficient by coefficient. -/
def polynomialMoment (P : ℚ[X]) : ℚ :=
  ∑ n ∈ P.support, P.coeff n * monomialMoment n

/-- The common denominator `D(t) = product_j (t + poles_j^2)`. -/
def polePolynomial {h : ℕ} (poles : Fin h → ℕ) : ℚ[X] :=
  ∏ j : Fin h, (X + C ((poles j : ℚ) ^ (2 : ℕ)))

/-- The polynomial part of the `n`th rational moment. -/
def quotientMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (n : ℕ) : ℚ[X] :=
  (W * X ^ n) /ₘ polePolynomial poles

/-- The derivative-denominator product at the `j`th pole. -/
def residueDenominator {h : ℕ} (poles : Fin h → ℕ)
    (j : Fin h) : ℚ :=
  ∏ l ∈ Finset.univ.erase j,
    ((poles l : ℚ) ^ (2 : ℕ) - (poles j : ℚ) ^ (2 : ℕ))

/-- The explicit simple-pole residue for `W(t) * t^n / D(t)`. -/
def residue {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (n : ℕ) (j : Fin h) : ℚ :=
  (W * X ^ n).eval (-((poles j : ℚ) ^ (2 : ℕ))) /
    residueDenominator poles j

/-- The constant coefficient in the affine `n`th moment. -/
def momentIntercept {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (n : ℕ) : ℚ :=
  polynomialMoment (quotientMoment W poles n) +
    ∑ j : Fin h, residue W poles n j *
      (-((poles j : ℚ) ^ (6 : ℕ)) * harmonicSeven (poles j) +
        (1 : ℚ) / (2 * (poles j : ℚ)) - (1 : ℚ) / 6)

/-- The coefficient of the zeta parameter in the affine `n`th moment. -/
def momentSlope {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (n : ℕ) : ℚ :=
  ∑ j : Fin h, residue W poles n j * (poles j : ℚ) ^ (6 : ℕ)

/-- The rational constant matrix of the Hankel pencil. -/
def interceptMatrix {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) :
    Matrix (Fin h) (Fin h) ℚ :=
  fun i j => momentIntercept W poles (i.val + j.val)

/-- The rational slope matrix of the Hankel pencil. -/
def slopeMatrix {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) :
    Matrix (Fin h) (Fin h) ℚ :=
  fun i j => momentSlope W poles (i.val + j.val)

/-- The actual finite polynomial matrix `X * slope + intercept`. -/
def momentPolynomialMatrix {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) :
    Matrix (Fin h) (Fin h) ℚ[X] :=
  (X : ℚ[X]) • (slopeMatrix W poles).map C +
    (interceptMatrix W poles).map C

/-- The rational affine-moment determinant supplied to normalization. -/
def momentDeterminant {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℚ[X] :=
  (momentPolynomialMatrix W poles).det

/-- Every entry is the stated affine moment, with its exact finite coefficients. -/
theorem momentPolynomialMatrix_apply {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (i j : Fin h) :
    momentPolynomialMatrix W poles i j =
      X * C (momentSlope W poles (i.val + j.val)) +
        C (momentIntercept W poles (i.val + j.val)) := by
  simp [momentPolynomialMatrix, slopeMatrix, interceptMatrix,
    Matrix.smul_apply, smul_eq_mul]

/-- The determinant has degree at most its matrix dimension. -/
theorem momentDeterminant_natDegree_le {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) :
    (momentDeterminant W poles).natDegree ≤ h := by
  simpa only [momentDeterminant, momentPolynomialMatrix, Fintype.card_fin] using
    Polynomial.natDegree_det_X_add_C_le
      (slopeMatrix W poles) (interceptMatrix W poles)

/-- The determinant's constant coefficient is the constant-matrix determinant. -/
theorem momentDeterminant_coeff_zero {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) :
    (momentDeterminant W poles).coeff 0 = (interceptMatrix W poles).det := by
  simpa only [momentDeterminant, momentPolynomialMatrix] using
    Polynomial.coeff_det_X_add_C_zero
      (slopeMatrix W poles) (interceptMatrix W poles)

/-- The coefficient at the dimension is exactly the slope-matrix determinant. -/
theorem momentDeterminant_coeff_card {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) :
    (momentDeterminant W poles).coeff h = (slopeMatrix W poles).det := by
  simpa only [momentDeterminant, momentPolynomialMatrix, Fintype.card_fin] using
    Polynomial.coeff_det_X_add_C_card
      (slopeMatrix W poles) (interceptMatrix W poles)

/-- A nonzero slope determinant proves that the constructed polynomial is nonzero. -/
theorem momentDeterminant_ne_zero {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hslope : (slopeMatrix W poles).det ≠ 0) :
    momentDeterminant W poles ≠ 0 := by
  intro hz
  have hc := momentDeterminant_coeff_card W poles
  rw [hz, Polynomial.coeff_zero] at hc
  exact hslope hc.symm

/-- Nonvanishing of the top coefficient makes the degree bound sharp. -/
theorem momentDeterminant_natDegree_eq {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hslope : (slopeMatrix W poles).det ≠ 0) :
    (momentDeterminant W poles).natDegree = h := by
  apply le_antisymm (momentDeterminant_natDegree_le W poles)
  by_contra hle
  have hlt : (momentDeterminant W poles).natDegree < h := lt_of_not_ge hle
  have hc := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [momentDeterminant_coeff_card W poles] at hc
  exact hslope hc

/-- Under the same finite nonsingularity condition, the leading coefficient is explicit. -/
theorem momentDeterminant_leadingCoeff {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hslope : (slopeMatrix W poles).det ≠ 0) :
    (momentDeterminant W poles).leadingCoeff = (slopeMatrix W poles).det := by
  rw [Polynomial.leadingCoeff, momentDeterminant_natDegree_eq W poles hslope]
  exact momentDeterminant_coeff_card W poles

/-- Evaluation commutes with the constructed determinant over any commutative ring. -/
theorem momentDeterminant_eval₂_map {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    {R : Type*} [CommRing R] (f : ℚ →+* R) (x : R) :
    Polynomial.eval₂ f x (momentDeterminant W poles) =
      Matrix.det (fun i j : Fin h =>
        x * f (slopeMatrix W poles i j) + f (interceptMatrix W poles i j)) := by
  change (Polynomial.eval₂RingHom f x)
    ((momentPolynomialMatrix W poles).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [momentPolynomialMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- The real evaluation identity needed at the actual real zeta value. -/
theorem momentDeterminant_eval₂ {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (x : ℝ) :
    Polynomial.eval₂ (Rat.castHom ℝ) x (momentDeterminant W poles) =
      Matrix.det (fun i j : Fin h =>
        x * (slopeMatrix W poles i j : ℝ) + (interceptMatrix W poles i j : ℝ)) :=
  momentDeterminant_eval₂_map W poles (Rat.castHom ℝ) x

end Zeta7Spine.AffineMomentDeterminant
