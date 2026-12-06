import OddZetaConditional.Zeta7CarryWindow

/-!
# Strict bounds for the actual Euler carries

The classical Euler enclosure bounds the factorial-scaled lower-endpoint
error. Consecutive errors give the correction in the exact carry window.
This yields `-(k + 1) < eulerCarry k < k + 1` for every `k >= 2`,
without a cofinal hypothesis or a monotonicity assumption on the endpoints.

PREPARED_SOURCE: this new module awaits assigned native elaboration.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta7CarryBounds

open Zeta7EulerCertificate Zeta7EulerEnclosure Zeta7DiagonalEquivalence
open Zeta7CarryWitness Zeta7CarryWindow

/-- Error of the actual rational lower endpoint after factorial scaling. -/
def factorialEulerError (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (oddZeta 3 - (eulerLowerRational (k * k) : ℝ))

private theorem lowerRational_cast (J : ℕ) :
    (eulerLowerRational J : ℝ) = (eulerNum J : ℝ) / (eulerDen J : ℝ) := by
  dsimp only [eulerLowerRational]
  push_cast
  rfl

/-- The strict diagonal error bound follows from the already established
width-plus-margin estimate by dropping its positive margin. -/
theorem factorialEulerError_bounds (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ factorialEulerError k ∧
      factorialEulerError k < 1 / ((k : ℝ) + 2) := by
  obtain ⟨hl, hu⟩ := ZETA7_EULER_ENCLOSURE (k * k)
  rw [add_div, eulerWidth_readout] at hu
  have hlo : 0 ≤ oddZeta 3 -
      (eulerNum (k * k) : ℝ) / (eulerDen (k * k) : ℝ) :=
    sub_nonneg.mpr hl
  have hhi : oddZeta 3 -
      (eulerNum (k * k) : ℝ) / (eulerDen (k * k) : ℝ) ≤
      (64 / 63 : ℝ) / (2 : ℝ) ^ (k * k) := by
    linarith only [hu]
  have hgap := diagonal_width_add_margin k hk
  rw [mul_div_assoc] at hgap
  have hmargin : 0 < 1 / (2 : ℝ) ^ (k * k) := by positivity
  have hwidth : (k.factorial : ℝ) *
      ((64 / 63 : ℝ) / (2 : ℝ) ^ (k * k)) < 1 / ((k : ℝ) + 2) := by
    linarith only [hgap, hmargin]
  unfold factorialEulerError
  rw [lowerRational_cast]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) hlo
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)) hwidth

/-- The correction is the defect between two consecutive factorial errors. -/
theorem eulerCorrection_eq_errors (k : ℕ) :
    (eulerCorrection k : ℝ) =
      ((k : ℝ) + 1) * factorialEulerError k - factorialEulerError (k + 1) := by
  dsimp only [eulerCorrection, factorialEulerError]
  push_cast
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Sharper real bounds for the exact correction; no endpoint monotonicity
is needed because both endpoints enclose the same zeta value. -/
theorem eulerCorrection_real_bounds (k : ℕ) (hk : 2 ≤ k) :
    -(1 / ((k : ℝ) + 3)) < (eulerCorrection k : ℝ) ∧
      (eulerCorrection k : ℝ) < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  have h0 := factorialEulerError_bounds k hk
  have h1 := factorialEulerError_bounds (k + 1) (by omega)
  have h1upper : factorialEulerError (k + 1) < 1 / ((k : ℝ) + 3) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 2 = 3 by norm_num] using h1.2
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hmul0 : 0 ≤ ((k : ℝ) + 1) * factorialEulerError k :=
    mul_nonneg hkpos.le h0.1
  have hmul1 : ((k : ℝ) + 1) * factorialEulerError k <
      ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    calc
      _ < ((k : ℝ) + 1) * (1 / ((k : ℝ) + 2)) :=
        mul_lt_mul_of_pos_left h0.2 hkpos
      _ = _ := by ring
  rw [eulerCorrection_eq_errors]
  constructor <;> linarith only [hmul0, hmul1, h1.1, h1upper]

/-- The rational correction lies strictly between minus one and one. -/
theorem eulerCorrection_bounds (k : ℕ) (hk : 2 ≤ k) :
    (-1 : ℚ) < eulerCorrection k ∧ eulerCorrection k < 1 := by
  have h := eulerCorrection_real_bounds k hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hleft : 1 / ((k : ℝ) + 3) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 3)).2
    linarith only [hk0]
  have hright : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
    linarith
  have hlo : (-1 : ℝ) < (eulerCorrection k : ℝ) := by
    linarith only [h.1, hleft]
  have hhi : (eulerCorrection k : ℝ) < 1 := lt_trans h.2 hright
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- Every carry is strictly smaller in absolute value than the next
factorial multiplier. This is a theorem about the actual rounded sequence. -/
theorem eulerCarry_bounds (k : ℕ) (hk : 2 ≤ k) :
    -((k : ℤ) + 1) < eulerCarry k ∧ eulerCarry k < (k : ℤ) + 1 := by
  have he := carryWindowExpression_eq k
  change ((k : ℚ) + 1) * eulerFraction k - (k : ℚ) / 2 + eulerCorrection k =
    (eulerCarry k : ℚ) + eulerFraction (k + 1) at he
  have hepsilon := eulerCorrection_bounds k hk
  have hs0 := eulerFraction_nonneg k
  have hs1 := eulerFraction_lt_one k
  have ht0 := eulerFraction_nonneg (k + 1)
  have ht1 := eulerFraction_lt_one (k + 1)
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℚ) + 1 := by positivity
  have hmul0 : 0 ≤ ((k : ℚ) + 1) * eulerFraction k :=
    mul_nonneg hkpos.le hs0
  have hmul1 : ((k : ℚ) + 1) * eulerFraction k < (k : ℚ) + 1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs1 hkpos
  have hlo : -((k : ℚ) + 1) < (eulerCarry k : ℚ) := by
    linarith only [he, hepsilon.1, ht1, hkQ, hmul0]
  have hhi : (eulerCarry k : ℚ) < (k : ℚ) + 1 := by
    linarith only [he, hepsilon.2, ht0, hkQ, hmul1]
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

end AttackOnZeta.Zeta7CarryBounds
