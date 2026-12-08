import Zeta7Native.CoefficientClearing_uncompiled
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# E05: canonical coefficient-denominator normalization

The denominator is the least common multiple of the reduced denominators
of the nonzero rational coefficients. The integer polynomial is constructed
from the numerators after multiplication by that exact denominator.
No entrywise matrix denominator, arbitrary localization multiplier, or
product of coefficient denominators is substituted for this LCM.

This native arithmetic attachment proves positivity and minimality of
the clearing denominator, the polynomial map identity, the degree bound,
and the real evaluation identity. It also supplies normalization by the
absolute value of the leading coefficient, preserving positive evaluations.

Prepared source and static inspection only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed. Intended
environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.CanonicalNormalization

/-- The exact LCM of the reduced coefficient denominators. For the zero
polynomial the support is empty and this denominator is one. -/
def denominator (F : ℚ[X]) : ℕ :=
  F.support.lcm (fun i : ℕ => (F.coeff i).den)

/-- The integer coefficients after multiplication by the canonical LCM.
The finite vector includes every coefficient through the natural degree. -/
def integerPolynomial (F : ℚ[X]) : ℤ[X] :=
  Polynomial.ofFn (F.natDegree + 1)
    (fun i : Fin (F.natDegree + 1) =>
      (((denominator F : ℚ) * F.coeff (i : ℕ)).num))

theorem denominator_pos (F : ℚ[X]) : 0 < denominator F := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (F.coeff i).den_ne_zero)

/-- Divisibility by the canonical denominator is exactly simultaneous
divisibility by all coefficient denominators, including zero coefficients. -/
theorem denominator_dvd_iff_coeff (F : ℚ[X]) (d : ℕ) :
    denominator F ∣ d ↔ ∀ i : ℕ, (F.coeff i).den ∣ d := by
  unfold denominator
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h i
    by_cases hi : i ∈ F.support
    · exact h i hi
    · have hzero : F.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hzero]
  · intro h i _
    exact h i

theorem coefficient_den_dvd (F : ℚ[X]) (i : ℕ) :
    (F.coeff i).den ∣ denominator F :=
  (denominator_dvd_iff_coeff F (denominator F)).mp dvd_rfl i

/-- Exact comparison of the native finite-prefix LCM and the original support LCM.
This proves value preservation without changing the existing denominator definition. -/
theorem denominator_eq_native (F : ℚ[X]) :
    denominator F =
      Zeta7Native.commonDenominator
        (Zeta7Native.coefficientWindow (F.natDegree + 1) F.coeff) := by
  apply Nat.dvd_antisymm
  · apply (denominator_dvd_iff_coeff F _).mpr
    intro i
    by_cases hi : i < F.natDegree + 1
    · have hself : Zeta7Native.commonDenominator
            (Zeta7Native.coefficientWindow (F.natDegree + 1) F.coeff) ∣
          Zeta7Native.commonDenominator
            (Zeta7Native.coefficientWindow (F.natDegree + 1) F.coeff) := dvd_rfl
      exact (Zeta7Native.windowDenominator_dvd_iff
        (F.natDegree + 1) F.coeff _).mp hself i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_succ_le (Nat.le_of_not_gt hi))]
      simp
  · apply (Zeta7Native.windowDenominator_dvd_iff
      (F.natDegree + 1) F.coeff _).mpr
    intro i _
    exact coefficient_den_dvd F i

/-- The arithmetic proof is supplied by the Lean-core kernel. -/
private theorem intCast_num_mul_of_den_dvd (r : ℚ) (d : ℕ)
    (hden : r.den ∣ d) :
    ((((d : ℚ) * r).num : ℤ) : ℚ) = (d : ℚ) * r :=
  Zeta7Native.intCast_num_mul_of_den_dvd r d hden

theorem coeff_integerPolynomial (F : ℚ[X]) (i : ℕ) :
    (integerPolynomial F).coeff i =
      ((denominator F : ℚ) * F.coeff i).num := by
  unfold integerPolynomial
  by_cases hi : i < F.natDegree + 1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hi
  · have hge : F.natDegree + 1 ≤ i := le_of_not_gt hi
    have hcoeff : F.coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hge, hcoeff]
    simp

/-- Exact polynomial identity for the canonical clearing factor. -/
theorem map_integerPolynomial (F : ℚ[X]) :
    (integerPolynomial F).map (Int.castRingHom ℚ) =
      Polynomial.C (denominator F : ℚ) * F := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_integerPolynomial]
  change ((((denominator F : ℚ) * F.coeff i).num : ℤ) : ℚ) =
    (denominator F : ℚ) * F.coeff i
  exact intCast_num_mul_of_den_dvd (F.coeff i) (denominator F)
    (coefficient_den_dvd F i)

theorem natDegree_integerPolynomial_le (F : ℚ[X]) :
    (integerPolynomial F).natDegree ≤ F.natDegree := by
  unfold integerPolynomial
  apply Nat.lt_succ_iff.mp
  exact Polynomial.ofFn_natDegree_lt
    (show 1 ≤ F.natDegree + 1 by omega) _

/-- Real evaluation commutes with the exact canonical denominator clearing. -/
theorem eval₂_integerPolynomial (F : ℚ[X]) (x : ℝ) :
    (integerPolynomial F).eval₂ (Int.castRingHom ℝ) x =
      (denominator F : ℝ) * F.eval₂ (Rat.castHom ℝ) x := by
  have h := congrArg (fun P : ℚ[X] => P.eval₂ (Rat.castHom ℝ) x)
    (map_integerPolynomial F)
  rw [Polynomial.eval₂_map, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) =
      Int.castRingHom ℝ := by
    apply RingHom.ext
    intro z
    simp
  rw [hcomp] at h
  simpa using h

/-- Any positive natural multiplier that clears all polynomial
coefficients is divisible by the canonical denominator. -/
theorem denominator_dvd_of_map_eq (F : ℚ[X]) (d : ℕ) (Q : ℤ[X])
    (hd : 0 < d)
    (hclear : Q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * F) :
    denominator F ∣ d := by
  apply (denominator_dvd_iff_coeff F d).mpr
  intro i
  have hcoeff := congrArg (fun P : ℚ[X] => P.coeff i) hclear
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
  change (Q.coeff i : ℚ) = (d : ℚ) * F.coeff i at hcoeff
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrep : F.coeff i = (Q.coeff i : ℚ) / (d : ℚ) :=
    (eq_div_iff hdQ).mpr (by simpa only [mul_comm] using hcoeff.symm)
  have hdenZ : ((F.coeff i).den : ℤ) ∣ (d : ℤ) := by
    rw [hrep]
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using
      (Rat.den_dvd (Q.coeff i) (d : ℤ))
  exact_mod_cast hdenZ

/-- The canonical denominator is the least positive coefficient clearer. -/
theorem denominator_le_of_map_eq (F : ℚ[X]) (d : ℕ) (Q : ℤ[X])
    (hd : 0 < d)
    (hclear : Q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * F) :
    denominator F ≤ d :=
  Nat.le_of_dvd hd (denominator_dvd_of_map_eq F d Q hd hclear)

/-- Normalize by the absolute leading coefficient, so positive real
evaluations remain positive whenever the original polynomial is nonzero. -/
def positiveNormalize (P : ℚ[X]) : ℚ[X] :=
  Polynomial.C (|P.leadingCoeff|⁻¹) * P

theorem natDegree_positiveNormalize_le (P : ℚ[X]) :
    (positiveNormalize P).natDegree ≤ P.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [positiveNormalize, Polynomial.coeff_eq_zero_of_natDegree_lt hi]

/-- Exact real evaluation of normalization by the absolute leading
coefficient. The identity also covers zero using division's zero convention. -/
theorem eval₂_positiveNormalize (P : ℚ[X]) (x : ℝ) :
    (positiveNormalize P).eval₂ (Rat.castHom ℝ) x =
      P.eval₂ (Rat.castHom ℝ) x / |(P.leadingCoeff : ℝ)| := by
  rw [positiveNormalize, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  change (((|P.leadingCoeff|⁻¹ : ℚ) : ℝ)) *
    P.eval₂ (Rat.castHom ℝ) x =
      P.eval₂ (Rat.castHom ℝ) x / |(P.leadingCoeff : ℝ)|
  rw [Rat.cast_inv, Rat.cast_abs, div_eq_mul_inv, mul_comm]

/-- Raw positive evaluation suffices for positivity after absolute
leading-coefficient normalization; no separate sign premise is needed. -/
theorem eval₂_positiveNormalize_pos (P : ℚ[X]) (x : ℝ)
    (hpos : 0 < P.eval₂ (Rat.castHom ℝ) x) :
    0 < (positiveNormalize P).eval₂ (Rat.castHom ℝ) x := by
  have hP : P ≠ 0 := by
    intro hzero
    simp [hzero] at hpos
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlcR : (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hlc
  rw [eval₂_positiveNormalize]
  exact div_pos hpos (abs_pos.mpr hlcR)

end Zeta7Spine.CanonicalNormalization
