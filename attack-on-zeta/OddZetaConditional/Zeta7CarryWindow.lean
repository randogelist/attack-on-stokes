import OddZetaConditional.Zeta7CarryWitness
import Mathlib.Data.Rat.Floor

/-!
# Exact zero-carry windows for the rational Euler endpoints

The fractional part and the correction term below are computed from the
same exact lower endpoints used by `roundedEuler`. The carry is the floor
of an explicit rational expression. Its vanishing is equivalent to
membership in a half-open interval of width `1 / (k + 1)`.

The module also gives the quotient/remainder readout of the fractional
part and an equivalence between cofinal window escape and the existing
cofinal carry certificate. It does not construct either cofinal input.
Positivity or asymptotic bounds for the correction are not needed for
these exact identities and are not asserted here.

PREPARED_SOURCE: this new module awaits assigned native elaboration.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7CarryWindow

open Zeta7EulerCertificate Zeta7RoundedEuler Zeta7CarryWitness

/-- The exact rational lower endpoint from the Euler certificate. -/
def eulerLowerRational (J : ℕ) : ℚ :=
  (eulerNum J : ℚ) / (eulerDen J : ℚ)

/-- Numerator of the rational quantity being rounded. -/
def roundingNumerator (k : ℕ) : ℤ :=
  2 * (k.factorial : ℤ) * eulerNum (k * k) + (eulerDen (k * k) : ℤ)

/-- Positive denominator of the rational quantity being rounded. -/
def roundingDenominator (k : ℕ) : ℕ :=
  2 * eulerDen (k * k)

/-- The Euclidean remainder whose normalization is the fractional part. -/
def roundingRemainder (k : ℕ) : ℤ :=
  roundingNumerator k % (roundingDenominator k : ℤ)

theorem roundingDenominator_pos (k : ℕ) : 0 < roundingDenominator k := by
  exact Nat.mul_pos (by decide) (eulerDen_pos (k * k))

theorem roundedEuler_eq_quotient (k : ℕ) :
    roundedEuler k = roundingNumerator k / (roundingDenominator k : ℤ) := by
  simp only [roundedEuler, roundingNumerator, roundingDenominator,
    Nat.cast_mul, Nat.cast_ofNat]

theorem rounding_quotient_readout (k : ℕ) :
    (roundingNumerator k : ℚ) / (roundingDenominator k : ℚ) =
      (k.factorial : ℚ) * eulerLowerRational (k * k) + 1 / 2 := by
  have hD : (eulerDen (k * k) : ℚ) ≠ 0 := by
    exact_mod_cast (eulerDen_pos (k * k)).ne'
  dsimp only [roundingNumerator, roundingDenominator, eulerLowerRational]
  push_cast
  field_simp [hD] <;> ring

/-- The executable integer quotient is exactly rounding by adding one half
and taking the floor of the actual rational Euler endpoint. -/
theorem roundedEuler_eq_floor (k : ℕ) :
    roundedEuler k =
      ⌊(k.factorial : ℚ) * eulerLowerRational (k * k) + 1 / 2⌋ := by
  rw [← rounding_quotient_readout k, Rat.floor_intCast_div_natCast]
  exact roundedEuler_eq_quotient k

/-- The fractional part in the exact carry-window identity. -/
def eulerFraction (k : ℕ) : ℚ :=
  Int.fract ((k.factorial : ℚ) * eulerLowerRational (k * k) + 1 / 2)

/-- A computable quotient/remainder readout, with no real approximation. -/
theorem eulerFraction_eq_remainder (k : ℕ) :
    eulerFraction k =
      (roundingRemainder k : ℚ) / (roundingDenominator k : ℚ) := by
  unfold eulerFraction
  rw [← rounding_quotient_readout k]
  exact Int.fract_div_intCast_eq_div_intCast_mod

theorem eulerFraction_nonneg (k : ℕ) : 0 ≤ eulerFraction k :=
  Int.fract_nonneg _

theorem eulerFraction_lt_one (k : ℕ) : eulerFraction k < 1 :=
  Int.fract_lt_one _

/-- The exact change in lower endpoints after scaling by the next factorial. -/
def eulerCorrection (k : ℕ) : ℚ :=
  ((k + 1).factorial : ℚ) *
    (eulerLowerRational ((k + 1) * (k + 1)) - eulerLowerRational (k * k))

/-- The rational expression whose floor is the carry. -/
def carryWindowExpression (k : ℕ) : ℚ :=
  ((k : ℚ) + 1) * eulerFraction k - (k : ℚ) / 2 + eulerCorrection k

/-- The exact error after extracting the integer carry is the next
fractional part, so it lies in `[0, 1)`. -/
theorem carryWindowExpression_eq (k : ℕ) :
    carryWindowExpression k = (eulerCarry k : ℚ) + eulerFraction (k + 1) := by
  dsimp only [carryWindowExpression, eulerFraction, eulerCorrection, Int.fract]
  rw [← roundedEuler_eq_floor k, ← roundedEuler_eq_floor (k + 1)]
  simp only [eulerCarry, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- The exact floor identity for the actual carry sequence. -/
theorem eulerCarry_eq_floor (k : ℕ) :
    eulerCarry k = ⌊carryWindowExpression k⌋ := by
  rw [carryWindowExpression_eq, Int.floor_intCast_add]
  simp only [eulerFraction, Int.floor_fract, add_zero]

theorem eulerCarry_eq_zero_iff_expression (k : ℕ) :
    eulerCarry k = 0 ↔
      0 ≤ carryWindowExpression k ∧ carryWindowExpression k < 1 := by
  rw [eulerCarry_eq_floor, Int.floor_eq_iff]
  simp only [Int.cast_zero, zero_add]

/-- Included left endpoint of the zero-carry window. -/
def carryWindowLower (k : ℕ) : ℚ :=
  ((k : ℚ) / 2 - eulerCorrection k) / ((k : ℚ) + 1)

/-- Excluded right endpoint of the zero-carry window. -/
def carryWindowUpper (k : ℕ) : ℚ :=
  ((k : ℚ) / 2 + 1 - eulerCorrection k) / ((k : ℚ) + 1)

/-- Exact zero-carry membership, including the endpoint conventions. -/
theorem eulerCarry_eq_zero_iff_window (k : ℕ) :
    eulerCarry k = 0 ↔
      carryWindowLower k ≤ eulerFraction k ∧
        eulerFraction k < carryWindowUpper k := by
  rw [eulerCarry_eq_zero_iff_expression]
  dsimp only [carryWindowExpression, carryWindowLower, carryWindowUpper]
  have hk : 0 < (k : ℚ) + 1 := by positivity
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · apply (div_le_iff₀ hk).2
      nlinarith only [hl]
    · apply (lt_div_iff₀ hk).2
      nlinarith only [hu]
  · rintro ⟨hl, hu⟩
    have hl' := (div_le_iff₀ hk).1 hl
    have hu' := (lt_div_iff₀ hk).1 hu
    constructor <;> nlinarith only [hl', hu']

/-- The window width is independent of the exact correction term. -/
theorem carryWindow_width (k : ℕ) :
    carryWindowUpper k - carryWindowLower k = 1 / ((k : ℚ) + 1) := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  unfold carryWindowUpper carryWindowLower
  field_simp [hk] <;> ring

theorem carryWindow_center (k : ℕ) :
    (carryWindowLower k + carryWindowUpper k) / 2 =
      1 / 2 - eulerCorrection k / ((k : ℚ) + 1) := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  unfold carryWindowUpper carryWindowLower
  field_simp [hk] <;> ring

/-- Escape from the half-open zero-carry window. -/
def WindowEscape (k : ℕ) : Prop :=
  eulerFraction k < carryWindowLower k ∨ carryWindowUpper k ≤ eulerFraction k

theorem eulerCarry_ne_zero_iff_windowEscape (k : ℕ) :
    eulerCarry k ≠ 0 ↔ WindowEscape k := by
  unfold WindowEscape
  constructor
  · intro hne
    by_cases hl : carryWindowLower k ≤ eulerFraction k
    · right
      apply le_of_not_gt
      intro hu
      exact hne ((eulerCarry_eq_zero_iff_window k).2 ⟨hl, hu⟩)
    · exact Or.inl (lt_of_not_ge hl)
  · rintro (hl | hu) hz
    · exact (not_lt_of_ge ((eulerCarry_eq_zero_iff_window k).1 hz).1) hl
    · exact (not_le_of_gt ((eulerCarry_eq_zero_iff_window k).1 hz).2) hu

/-- A single window escape supplies the existing explicit pair of checks. -/
theorem windowEscape_gives_witness (k : ℕ) (hk : 2 ≤ k)
    (hescape : WindowEscape k) :
    eulerCheck k (k * k) = true ∨
      eulerCheck (k + 1) ((k + 1) * (k + 1)) = true :=
  nonzero_carry_gives_witness k hk
    ((eulerCarry_ne_zero_iff_windowEscape k).2 hescape)

/-- OPEN arithmetic input: actual rational residues escape their windows
at arbitrarily large indices. -/
def CofinalWindowEscapeCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧ WindowEscape k

theorem cofinalWindowEscape_iff_cofinalCarry :
    CofinalWindowEscapeCertificate ↔ CofinalCarryCertificate := by
  constructor
  · intro h N
    obtain ⟨k, hk, hescape⟩ := h N
    exact ⟨k, hk, (eulerCarry_ne_zero_iff_windowEscape k).2 hescape⟩
  · intro h N
    obtain ⟨k, hk, hcarry⟩ := h N
    exact ⟨k, hk, (eulerCarry_ne_zero_iff_windowEscape k).1 hcarry⟩

/-- Conditional receiver for the actual zeta value. The exact window
identities do not themselves establish the cofinal escape hypothesis. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_WINDOW_ESCAPE
    (C : CofinalWindowEscapeCertificate) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_CARRY (cofinalWindowEscape_iff_cofinalCarry.1 C)

/-- A finite seed inherited from the already established carry at four. -/
theorem windowEscape_four : WindowEscape 4 := by
  apply (eulerCarry_ne_zero_iff_windowEscape 4).1
  rw [eulerCarry_four]
  norm_num

end AttackOnZeta.Zeta7CarryWindow
