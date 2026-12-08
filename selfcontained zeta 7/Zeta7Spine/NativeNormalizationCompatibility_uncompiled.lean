import Zeta7Native.CanonicalNormalization_uncompiled
import Zeta7Spine.NativePoleMomentCompatibility_uncompiled
import Zeta7Spine.SeriesIsolation.Moment_uncompiled

/-!
Exact compatibility candidate for the native normalized and denominator-
cleared ZETA7 moment determinant. All polynomial and real interfaces of
the original receiver are preserved. No new research input.
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace Zeta7Spine.NativeNormalizationCompatibility

open Zeta7Native
open Zeta7Spine.NativeMomentCompatibility
open Zeta7Spine.NativePoleMomentCompatibility

theorem toPolynomial_coeff (p : RatPolynomial) (n : Nat) :
    (toPolynomial p).coeff n = ratCoefficient p n := by
  induction p generalizing n with
  | nil => simp [toPolynomial, ratCoefficient]
  | cons c cs ih =>
      cases n with
      | zero => simp [toPolynomial, ratCoefficient, coeff_X_mul_zero]
      | succ n =>
          simp only [toPolynomial, coeff_add, coeff_C_succ, coeff_X_mul,
            zero_add, ratCoefficient, ih]

theorem leadingCoeffCore_eq (p : RatPolynomial) :
    leadingCoeffCore p = (toPolynomial p).leadingCoeff := by
  induction p with
  | nil => simp [leadingCoeffCore, toPolynomial]
  | cons c cs ih =>
      by_cases ht : leadingCoeffCore cs = 0
      · have hp : toPolynomial cs = 0 :=
          Polynomial.leadingCoeff_eq_zero.mp (ih.symm.trans ht)
        simp [leadingCoeffCore, ht, toPolynomial, hp, leadingCoeff_C]
      · have hp : toPolynomial cs ≠ 0 := by
          intro h
          apply ht
          rw [ih, h, leadingCoeff_zero]
        have hdeg : (C c : ℚ[X]).degree < (X * toPolynomial cs).degree := by
          apply degree_C_le.trans_lt
          rw [mul_comm X, degree_mul_X, degree_eq_natDegree hp]
          exact_mod_cast (Nat.zero_lt_succ (toPolynomial cs).natDegree)
        simp only [leadingCoeffCore, ht, if_false, toPolynomial,
          leadingCoeff_add_of_degree_lt hdeg]
        rw [mul_comm X, leadingCoeff_mul_X]
        exact ih

private theorem rat_abs_eq (q : ℚ) : q.abs = |q| := by
  by_cases h : 0 ≤ q
  · rw [Rat.abs_of_nonneg h, abs_of_nonneg h]
  · have hn : q ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [Rat.abs_of_nonpos hn, abs_of_nonpos hn]

theorem positiveNormalizeCore_eq (p : RatPolynomial) :
    toPolynomial (positiveNormalizeCore p) =
      CanonicalNormalization.positiveNormalize (toPolynomial p) := by
  rw [positiveNormalizeCore, toPolynomial_scale, leadingCoeffCore_eq,
    rat_abs_eq, CanonicalNormalization.positiveNormalize]

/-- Equality of the native LCM, not just divisibility by a clearer. -/
theorem commonDenominator_eq (p : RatPolynomial) :
    commonDenominator p = CanonicalNormalization.denominator (toPolynomial p) := by
  apply Nat.dvd_antisymm
  · apply (commonDenominator_dvd_iff_allCoeffs p _).mpr
    intro n
    rw [← toPolynomial_coeff]
    exact CanonicalNormalization.coefficient_den_dvd _ n
  · apply (CanonicalNormalization.denominator_dvd_iff_coeff _ _).mpr
    intro n
    rw [toPolynomial_coeff]
    exact (commonDenominator_dvd_iff_allCoeffs p _).mp dvd_rfl n

/-- Integer Horner representation, without trimming trailing zeroes. -/
def toIntegerPolynomial : IntPolynomial → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * toIntegerPolynomial cs

theorem toIntegerPolynomial_coeff (p : IntPolynomial) (n : Nat) :
    (toIntegerPolynomial p).coeff n = coefficient p n := by
  induction p generalizing n with
  | nil => simp [toIntegerPolynomial, coefficient]
  | cons c cs ih =>
      cases n with
      | zero => simp [toIntegerPolynomial, coefficient, coeff_X_mul_zero]
      | succ n =>
          simp only [toIntegerPolynomial, coeff_add, coeff_C_succ, coeff_X_mul,
            zero_add, coefficient, ih]

theorem clearCoefficients_eq (p : RatPolynomial) :
    toIntegerPolynomial (clearCoefficients p) =
      CanonicalNormalization.integerPolynomial (toPolynomial p) := by
  ext n
  rw [toIntegerPolynomial_coeff, coefficient_clearCoefficients,
    commonDenominator_eq, CanonicalNormalization.coeff_integerPolynomial,
    toPolynomial_coeff]

theorem normalizedMomentCore_eq {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    toPolynomial (normalizedMomentCore W poles) =
      Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (toPolynomial W) poles := by
  rw [normalizedMomentCore, positiveNormalizeCore_eq, native_pole_moment_determinant_eq] <;> rfl

theorem fullPencilDenominatorCore_eq {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) :
    fullPencilDenominatorCore W poles =
      CanonicalNormalization.denominator
        (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (toPolynomial W) poles) := by
  rw [fullPencilDenominatorCore, commonDenominator_eq, normalizedMomentCore_eq]

theorem clearedMomentCore_eq {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    toIntegerPolynomial (clearedMomentCore W poles) =
      Zeta7Spine.SeriesIsolation.Moment.clearedMoment (toPolynomial W) poles := by
  rw [clearedMomentCore, clearCoefficients_eq, normalizedMomentCore_eq] <;> rfl

/-- Exact, simultaneous readouts of the three finite objects consumed by
the original strong conditional closure. No positivity or RE assumption. -/
theorem actual_native_finite_packet_eq {h : Nat}
    (W : RatPolynomial) (poles : Fin h → Nat) :
    toPolynomial (normalizedMomentCore W poles) =
        Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (toPolynomial W) poles ∧
    fullPencilDenominatorCore W poles =
        CanonicalNormalization.denominator
          (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (toPolynomial W) poles) ∧
    toIntegerPolynomial (clearedMomentCore W poles) =
        Zeta7Spine.SeriesIsolation.Moment.clearedMoment (toPolynomial W) poles :=
  ⟨normalizedMomentCore_eq W poles, fullPencilDenominatorCore_eq W poles,
    clearedMomentCore_eq W poles⟩

end Zeta7Spine.NativeNormalizationCompatibility
