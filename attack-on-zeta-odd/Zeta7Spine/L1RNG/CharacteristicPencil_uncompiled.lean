import Zeta7Spine.L1RNG.CRTGenerator_uncompiled
import Zeta7Spine.LeadingCoefficientBridge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
E12. Construct the exact normalized characteristic pencil from the
actual moment family. For CRT-generated families, slope nonsingularity
follows from the separated finite numerator roots and pole indices.

No arbitrary characteristic-polynomial identification or RE assumption
is needed. Positivity at zeta and asymptotic energy are distinct.
Prepared B-Tier source; uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.CharacteristicPencil

def slope (F : MomentFamily) (k : ℕ) :
    Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ :=
  AffineMomentDeterminant.slopeMatrix (F.numerator k) (F.poles k)

def intercept (F : MomentFamily) (k : ℕ) :
    Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ :=
  AffineMomentDeterminant.interceptMatrix (F.numerator k) (F.poles k)

def state (F : MomentFamily) (k : ℕ) :
    Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ :=
  (slope F k)⁻¹ * intercept F k

def pencil {h : ℕ} (T : Matrix (Fin h) (Fin h) ℚ) :
    Matrix (Fin h) (Fin h) ℚ[X] :=
  (X : ℚ[X]) • (1 : Matrix (Fin h) (Fin h) ℚ[X]) + T.map C

theorem slope_mul_state (F : MomentFamily) (k : ℕ)
    (hs : (slope F k).det ≠ 0) :
    slope F k * state F k = intercept F k := by
  unfold state
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hs), one_mul]

theorem raw_det_factorization (F : MomentFamily) (k : ℕ)
    (hs : (slope F k).det ≠ 0) :
    F.raw k = C (slope F k).det * (pencil (state F k)).det := by
  have hmul :
      (slope F k).map C * pencil (state F k) =
        AffineMomentDeterminant.momentPolynomialMatrix
          (F.numerator k) (F.poles k) := by
    unfold pencil
    rw [Matrix.mul_add, Matrix.mul_smul, mul_one, ← Matrix.map_mul,
      slope_mul_state F k hs]
    rfl
  change (AffineMomentDeterminant.momentPolynomialMatrix
    (F.numerator k) (F.poles k)).det = _
  rw [← hmul, Matrix.det_mul]
  have hmap : ((slope F k).map C).det = C (slope F k).det := by
    exact (RingHom.map_det (C : ℚ →+* ℚ[X]) (slope F k)).symm
  rw [hmap]

theorem normalized_eq_signed_pencil (F : MomentFamily) (k : ℕ)
    (hs : (slope F k).det ≠ 0) :
    (pencil (state F k)).det = F.normalized k ∨
      (pencil (state F k)).det = -(F.normalized k) := by
  have hlc : (F.raw k).leadingCoeff = (slope F k).det :=
    AffineMomentDeterminant.momentDeterminant_leadingCoeff
      (F.numerator k) (F.poles k) hs
  have hn : F.normalized k =
      C (|(slope F k).det|⁻¹ * (slope F k).det) *
        (pencil (state F k)).det := by
    change C (|(F.raw k).leadingCoeff|⁻¹) * F.raw k = _
    rw [hlc, raw_det_factorization F k hs, ← mul_assoc, ← Polynomial.C_mul]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · right
    have hc : |(slope F k).det|⁻¹ * (slope F k).det = -1 := by
      rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hs]
    rw [hn, hc, map_neg, map_one, neg_one_mul, neg_neg]
  · left
    have hc : |(slope F k).det|⁻¹ * (slope F k).det = 1 := by
      rw [abs_of_pos hpos, inv_mul_cancel₀ hs]
    rw [hn, hc, map_one, one_mul]

def conjugate {h : ℕ} (T B : Matrix (Fin h) (Fin h) ℚ) :
    Matrix (Fin h) (Fin h) ℚ :=
  B⁻¹ * T * B

/-- Similarity changes the local basis, not the characteristic determinant. -/
theorem det_conjugate {h : ℕ} (T B : Matrix (Fin h) (Fin h) ℚ)
    (hB : B.det ≠ 0) :
    (pencil (conjugate T B)).det = (pencil T).det := by
  have hleft : (B⁻¹).map C * B.map C = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hB)]
    simp
  have hright : B.map C * (B⁻¹).map C = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hB)]
    simp
  have hmat : (B⁻¹).map C * pencil T * B.map C =
      pencil (conjugate T B) := by
    simp only [pencil, Matrix.mul_add, Matrix.mul_smul, mul_one,
      Matrix.add_mul, Matrix.smul_mul, hleft, conjugate, Matrix.map_mul]
  rw [← hmat, Matrix.det_mul_comm ((B⁻¹).map C * pencil T) (B.map C),
    ← Matrix.mul_assoc, hright, one_mul]

/-- Every generated pole is strictly above the numerator-root cutoff. -/
theorem generated_pole_above (g : GeneratorProgram) (k : ℕ)
    (j : Fin (g.family.dimension k)) :
    3 * k / 40 < g.family.poles k j := by
  change 3 * k / 40 < (g.poleIndices k).orderEmbOfFin rfl j + 1
  have hm := Finset.orderEmbOfFin_mem (g.poleIndices k) rfl j
  have ha := (Finset.mem_filter.mp hm).2
  simp only [GeneratorProgram.poleAllowed, Bool.and_eq_true,
    decide_eq_true_eq] at ha
  tauto

theorem generated_root_below (g : GeneratorProgram) (k i a : ℕ)
    (ha : a ∈ g.numeratorRoots k i) : a ≤ 3 * k / 40 := by
  have hm := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  omega

theorem generated_numerator_ne_zero_at_poles (g : GeneratorProgram) (k : ℕ)
    (j : Fin (g.family.dimension k)) :
    (g.family.numerator k).eval
      (LeadingCoefficientBridge.poleNodes (g.family.poles k) j) ≠ 0 := by
  change (g.numerator k).eval
      (LeadingCoefficientBridge.poleNodes (g.family.poles k) j) ≠ 0
  rw [GeneratorProgram.numerator, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply LeadingCoefficientBridge.weightPolynomial_eval_poleNodes_ne_zero
  intro j' a ha heq
  have hlo := generated_root_below g k i a ha
  have hhi := generated_pole_above g k j'
  omega

/-- Slope nonsingularity is generated, not a seed proof field. -/
theorem generated_slope_ne_zero (g : GeneratorProgram) (k : ℕ) :
    (slope g.family k).det ≠ 0 :=
  LeadingCoefficientBridge.slopeMatrix_det_ne_zero
    (g.family.numerator k) (g.family.poles k)
    (g.family_admissible k).2 (generated_numerator_ne_zero_at_poles g k)

theorem generated_signed_pencil (g : GeneratorProgram) (k : ℕ)
    (B : Matrix (Fin (g.family.dimension k)) (Fin (g.family.dimension k)) ℚ)
    (hB : B.det ≠ 0) :
    (pencil (conjugate (state g.family k) B)).det = g.family.normalized k ∨
      (pencil (conjugate (state g.family k) B)).det = -(g.family.normalized k) := by
  rw [det_conjugate _ _ hB]
  exact normalized_eq_signed_pencil g.family k (generated_slope_ne_zero g k)

end Zeta7Spine.L1RNG.CharacteristicPencil
