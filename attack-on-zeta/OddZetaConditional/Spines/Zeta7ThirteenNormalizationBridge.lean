import OddZetaConditional.Spines.Zeta7ThirteenHankel
import OddZetaConditional.Spines.Zeta7ToyLeadingValuation

/-!
# Transport the two finite arithmetic edges through rational normalization

The two imports are independent endpoints. This bridge consumes both:
the explicit residue matrix has determinant 11 modulo 13, and the actual
fixed-q toy leading-coefficient product has valuation 2268.

For every integral matrix A and denominator d prime to 13, a reduction
A mod 13 = d * reducedMatrix13 implies that the normalized rational
determinant has valuation -2281. Consequently its reduced denominator
contains 13^2281.

The reduction hypothesis is an ordinary finite matrix identity. This file
does not claim to construct a lift of the original Bernoulli moment matrix;
that identification is a subsequent edge. No cofinal assertion is made.

PREPARED_SOURCE: native paired results must be recorded separately.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ThirteenNormalizationBridge

open Zeta7ThirteenHankel Zeta7ToyLeadingValuation

private instance thirteenPrime : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The finite reduction required of a denominator-cleared integral lift. -/
def LiftReduction (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ) : Prop :=
  A.map (fun z : ℤ => (z : ZMod 13)) = (d : ZMod 13) • reducedMatrix13

/-- A lift representing a rational matrix whose 13-multiple has denominator d. -/
def scaledIntegralLift (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ) :
    Matrix (Fin 13) (Fin 13) ℚ :=
  ((13 : ℚ) * (d : ℚ))⁻¹ • A.map (fun z : ℤ => (z : ℚ))

def normalizedLiftDet (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ) : ℚ :=
  (scaledIntegralLift d A).det / (toyLeadingMagnitude : ℚ)

theorem lift_det_mod_thirteen (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hA : LiftReduction d A) :
    (A.det : ZMod 13) = (d : ZMod 13) ^ 13 * 11 := by
  change A.map (fun z : ℤ => (z : ZMod 13)) =
    (d : ZMod 13) • reducedMatrix13 at hA
  calc
    (A.det : ZMod 13) = ((d : ZMod 13) • reducedMatrix13).det := by
      rw [Int.cast_det, hA]
    _ = (d : ZMod 13) ^ 13 * 11 := by
      simp only [Matrix.det_smul, Fintype.card_fin, det_reducedMatrix13]

theorem lift_det_mod_ne_zero (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    (A.det : ZMod 13) ≠ 0 := by
  have hdmod : (d : ZMod 13) ≠ 0 := by
    intro hz
    exact hd ((ZMod.natCast_eq_zero_iff d 13).mp hz)
  rw [lift_det_mod_thirteen d A hA]
  exact mul_ne_zero (pow_ne_zero 13 hdmod) (by decide : (11 : ZMod 13) ≠ 0)

theorem lift_det_ne_zero (d : ℕ) (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) : A.det ≠ 0 := by
  intro hz
  have h := lift_det_mod_ne_zero d A hd hA
  apply h
  simp only [hz, Int.cast_zero]

theorem lift_det_rational_valuation (d : ℕ)
    (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    padicValRat 13 (A.det : ℚ) = 0 := by
  have hnd : ¬ (13 : ℤ) ∣ A.det := by
    intro hdiv
    exact lift_det_mod_ne_zero d A hd hA
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det 13).mpr hdiv)
  rw [padicValRat.of_int]
  exact_mod_cast (padicValInt.eq_zero_of_not_dvd hnd)

private theorem denominator_ne_zero (d : ℕ) (hd : ¬ 13 ∣ d) : d ≠ 0 := by
  intro hz
  exact hd (by simp [hz])

private theorem scale_valuation (d : ℕ) (hd : ¬ 13 ∣ d) :
    padicValRat 13 (((13 : ℚ) * (d : ℚ))⁻¹) = -1 := by
  have hdQ : (d : ℚ) ≠ 0 := by
    exact_mod_cast denominator_ne_zero d hd
  have h13 : padicValRat 13 (13 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [padicValRat.inv, padicValRat.mul (by norm_num) hdQ]
  simp only [h13, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd,
    Nat.cast_zero, add_zero]

theorem scaledIntegralLift_det_ne_zero (d : ℕ)
    (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    (scaledIntegralLift d A).det ≠ 0 := by
  have hdQ : (d : ℚ) ≠ 0 := by
    exact_mod_cast denominator_ne_zero d hd
  have hAQ : (A.det : ℚ) ≠ 0 := by
    exact_mod_cast lift_det_ne_zero d A hd hA
  unfold scaledIntegralLift
  rw [Matrix.det_smul, ← Int.cast_det]
  exact mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero (mul_ne_zero (by norm_num) hdQ))) hAQ

/-- The first edge supplies a unit determinant before undoing the 13 scaling. -/
theorem scaledIntegralLift_det_valuation (d : ℕ)
    (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    padicValRat 13 (scaledIntegralLift d A).det = -13 := by
  have hdQ : (d : ℚ) ≠ 0 := by
    exact_mod_cast denominator_ne_zero d hd
  have hAQ : (A.det : ℚ) ≠ 0 := by
    exact_mod_cast lift_det_ne_zero d A hd hA
  have hc : ((13 : ℚ) * (d : ℚ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) hdQ)
  unfold scaledIntegralLift
  rw [Matrix.det_smul, ← Int.cast_det,
    padicValRat.mul (pow_ne_zero _ hc) hAQ, padicValRat.pow,
    scale_valuation d hd, lift_det_rational_valuation d A hd hA] <;> norm_num

/-- Both independently constructed edges meet in the exact valuation -2281. -/
theorem normalizedLiftDet_valuation (d : ℕ)
    (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    padicValRat 13 (normalizedLiftDet d A) = -2281 := by
  have hL : (toyLeadingMagnitude : ℚ) ≠ 0 := by
    exact_mod_cast toyLeadingMagnitude_ne_zero
  unfold normalizedLiftDet
  rw [padicValRat.div (scaledIntegralLift_det_ne_zero d A hd hA) hL,
    scaledIntegralLift_det_valuation d A hd hA,
    toyLeadingMagnitude_rational_valuation] <;> norm_num

/-- The exact valuation forces a concrete prime power in the reduced denominator. -/
theorem normalizedLiftDet_denominator_divisible (d : ℕ)
    (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hd : ¬ 13 ∣ d) (hA : LiftReduction d A) :
    13 ^ 2281 ∣ (normalizedLiftDet d A).den := by
  have hv := normalizedLiftDet_valuation d A hd hA
  rw [padicValRat_def] at hv
  have hnum : 0 ≤ (padicValInt 13 (normalizedLiftDet d A).num : ℤ) :=
    Int.natCast_nonneg _
  have hden : 2281 ≤ padicValNat 13 (normalizedLiftDet d A).den := by omega
  exact (padicValNat_dvd_iff_le (p := 13)
    (normalizedLiftDet d A).den_ne_zero).2 hden

/-- The explicit integer residue model supplies one concrete lift. It is not
an identification of the original rational Bernoulli moment matrix. -/
theorem reducedHankel_lift : LiftReduction 1 (reducedHankel ℤ) := by
  unfold LiftReduction
  ext i j
  simp [reducedMatrix13, reducedHankel]

/-- An unconditional finite specialization of the two-edge bridge. -/
theorem reducedModel_normalized_valuation :
    padicValRat 13 (normalizedLiftDet 1 (reducedHankel ℤ)) = -2281 :=
  normalizedLiftDet_valuation 1 (reducedHankel ℤ) (by norm_num) reducedHankel_lift

theorem reducedModel_denominator_divisible :
    13 ^ 2281 ∣ (normalizedLiftDet 1 (reducedHankel ℤ)).den :=
  normalizedLiftDet_denominator_divisible 1 (reducedHankel ℤ)
    (by norm_num) reducedHankel_lift

end AttackOnZeta.Zeta7ThirteenNormalizationBridge
