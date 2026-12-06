import OddZetaConditional.Zeta7CarryBounds

/-!
# Cofinal nonzero carries characterize irrationality of the actual zeta(7)

The converse to the carry receiver uses the generic factorial-separation
theorem. The actual rounded Euler error has absolute value less than
three quarters. A zero carry multiplies this error by `k + 1`; therefore
a factorial-separation witness forces a nonzero carry at that same index.

The equivalence does not construct its cofinal arithmetic certificate.
PREPARED_SOURCE: this new module awaits assigned native elaboration.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta7CarryEquivalence

open Zeta7RoundedEuler Zeta7CarryWitness Zeta7CarryWindow Zeta7CarryBounds

/-- Error of the specific executable rounded Euler integer. -/
def roundedEulerError (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * oddZeta 3 - (roundedEuler k : ℝ)

/-- Separate the lower-endpoint error from the exact fractional part. -/
theorem roundedEulerError_eq (k : ℕ) :
    roundedEulerError k =
      factorialEulerError k + (eulerFraction k : ℝ) - 1 / 2 := by
  have hsQ : eulerFraction k =
      (k.factorial : ℚ) * eulerLowerRational (k * k) + 1 / 2 -
        (roundedEuler k : ℚ) := by
    dsimp only [eulerFraction, Int.fract]
    rw [← roundedEuler_eq_floor k]
  have hsR : (eulerFraction k : ℝ) =
      (k.factorial : ℝ) * (eulerLowerRational (k * k) : ℝ) + 1 / 2 -
        (roundedEuler k : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hsQ
    push_cast at h
    exact h
  unfold roundedEulerError factorialEulerError
  rw [hsR]
  ring

/-- A uniform strict error bound valid from index two onward. -/
theorem roundedEulerError_abs_lt_three_quarters (k : ℕ) (hk : 2 ≤ k) :
    |roundedEulerError k| < (3 / 4 : ℝ) := by
  have hd := factorialEulerError_bounds k hk
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmargin : 1 / ((k : ℝ) + 2) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
    nlinarith only [hkR]
  have hdquarter : factorialEulerError k < (1 / 4 : ℝ) :=
    lt_of_lt_of_le hd.2 hmargin
  have hs0 : 0 ≤ (eulerFraction k : ℝ) := by
    exact_mod_cast eulerFraction_nonneg k
  have hs1 : (eulerFraction k : ℝ) < 1 := by
    exact_mod_cast eulerFraction_lt_one k
  rw [roundedEulerError_eq]
  apply abs_lt.mpr
  constructor
  · linarith only [hd.1, hs0]
  · linarith only [hdquarter, hs1]

/-- A zero carry makes consecutive rounded errors follow the exact
factorial recurrence. -/
theorem roundedEulerError_succ_of_carry_zero (k : ℕ) (hzero : eulerCarry k = 0) :
    roundedEulerError (k + 1) = ((k : ℝ) + 1) * roundedEulerError k := by
  have ht : roundedEuler (k + 1) = ((k : ℤ) + 1) * roundedEuler k :=
    sub_eq_zero.mp hzero
  unfold roundedEulerError
  rw [ht, Nat.factorial_succ]
  push_cast
  ring

/-- A separated factorial multiple forces nonzero carry at the same
index, rather than only a successful checker at one of two indices. -/
theorem nonzero_carry_of_rounded_error_separation (k : ℕ) (hk : 2 ≤ k)
    (hsep : 1 / ((k : ℝ) + 2) < |roundedEulerError k|) :
    eulerCarry k ≠ 0 := by
  intro hzero
  have hnext := roundedEulerError_abs_lt_three_quarters (k + 1) (by omega)
  rw [roundedEulerError_succ_of_carry_zero k hzero, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at hnext
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hthreshold : (3 / 4 : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
    nlinarith only [hkR]
  have hscaled : ((k : ℝ) + 1) / ((k : ℝ) + 2) <
      ((k : ℝ) + 1) * |roundedEulerError k| := by
    calc
      _ = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 2)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hsep (by positivity)
  linarith only [hnext, hthreshold, hscaled]

/-- Irrationality supplies arbitrarily late factorial-separation witnesses,
each of which has nonzero carry in the actual rounded Euler sequence. -/
theorem cofinalCarry_of_irrational (hx : Irrational (oddZeta 3)) :
    CofinalCarryCertificate := by
  intro N
  obtain ⟨k, hk, hsep⟩ :=
    (FactorialSeparation.irrational_iff_cofinalFactorialSeparation (oddZeta 3)).1 hx
      (max N 2)
  refine ⟨k, hk, nonzero_carry_of_rounded_error_separation k
    (le_trans (le_max_right N 2) hk) ?_⟩
  exact hsep (roundedEuler k)

/-- Exact characterization. Neither side is asserted without an input. -/
theorem ZETA7_CARRY_IFF :
    CofinalCarryCertificate ↔ Irrational (oddZeta 3) :=
  ⟨ZETA7_IRRATIONAL_OF_COFINAL_CARRY, cofinalCarry_of_irrational⟩

theorem ZETA7_WINDOW_ESCAPE_IFF :
    CofinalWindowEscapeCertificate ↔ Irrational (oddZeta 3) :=
  cofinalWindowEscape_iff_cofinalCarry.trans ZETA7_CARRY_IFF

end AttackOnZeta.Zeta7CarryEquivalence
