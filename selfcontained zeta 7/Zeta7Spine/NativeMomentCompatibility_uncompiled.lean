import Zeta7Native.Bernoulli_uncompiled
import Zeta7Native.AffineDeterminant_uncompiled
import Zeta7Spine.AffineMomentDeterminant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Compatibility candidate kept outside the selected series/N01 recipe.
The donor still imports the original Mathlib interfaces by design.
This file must be checked as a distinct generated-bundle target before
replacing the existing moment implementation. It introduces no RE input.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.NativeMomentCompatibility

theorem chooseCore_eq_choose (n k : Nat) :
    Zeta7Native.chooseCore n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => simp only [Zeta7Native.chooseCore, Nat.choose_succ_succ, ih]

theorem sumRatFin_eq_sum (n : Nat) (f : Fin n → ℚ) :
    Zeta7Native.sumRatFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [Zeta7Native.sumRatFin]
  | succ n ih => rw [Zeta7Native.sumRatFin, Fin.sum_univ_succ, ih]

theorem bernoulliPositive_eq_bernoulli' (n : Nat) :
    Zeta7Native.bernoulliPositive n = bernoulli' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Zeta7Native.bernoulliPositive_step, bernoulli'_def', sumRatFin_eq_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [chooseCore_eq_choose, ih i.val i.isLt] <;>
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt i.isLt)]

theorem bernoulliCore_eq_bernoulli (n : Nat) :
    Zeta7Native.bernoulliCore n = bernoulli n := by
  simp only [Zeta7Native.bernoulliCore, bernoulli, bernoulliPositive_eq_bernoulli']

theorem harmonicSevenCore_eq (j : Nat) :
    Zeta7Native.harmonicSevenCore j = AffineMomentDeterminant.harmonicSeven j := by
  simp only [Zeta7Native.harmonicSevenCore, sumRatFin_eq_sum,
    AffineMomentDeterminant.harmonicSeven, Fin.sum_univ_eq_sum_range]

theorem monomialMomentCore_eq (n : Nat) :
    Zeta7Native.monomialMomentCore n = AffineMomentDeterminant.monomialMoment n := by
  simp only [Zeta7Native.monomialMomentCore, AffineMomentDeterminant.monomialMoment,
    chooseCore_eq_choose, bernoulliCore_eq_bernoulli]

theorem rationalDet_eq_det (n : Nat) (A : Zeta7Native.RatMatrix n) :
    Zeta7Native.rationalDet n A = Matrix.det A := by
  induction n with
  | zero => simp [Zeta7Native.rationalDet, Matrix.det_fin_zero]
  | succ n ih =>
      rw [Zeta7Native.rationalDet, sumRatFin_eq_sum, Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih] <;> rfl

/-- Ascending coefficient lists read as Mathlib polynomials. -/
def toPolynomial : Zeta7Native.RatPolynomial → ℚ[X]
  | [] => 0
  | c :: cs => C c + X * toPolynomial cs

theorem toPolynomial_add (p q : Zeta7Native.RatPolynomial) :
    toPolynomial (Zeta7Native.polyAdd p q) = toPolynomial p + toPolynomial q := by
  induction p generalizing q with
  | nil => simp [Zeta7Native.polyAdd, toPolynomial]
  | cons c p ih =>
      cases q with
      | nil => simp [Zeta7Native.polyAdd, toPolynomial]
      | cons d q =>
          simp only [Zeta7Native.polyAdd, toPolynomial, ih, map_add]
          ring

theorem toPolynomial_scale (r : ℚ) (p : Zeta7Native.RatPolynomial) :
    toPolynomial (Zeta7Native.scalePoly r p) = C r * toPolynomial p := by
  induction p with
  | nil => simp [Zeta7Native.scalePoly, toPolynomial]
  | cons c cs ih =>
      change C (r * c) + X * toPolynomial (Zeta7Native.scalePoly r cs) =
        C r * (C c + X * toPolynomial cs)
      rw [ih, map_mul]
      ring

theorem toPolynomial_mulAffine (a b : ℚ) (p : Zeta7Native.RatPolynomial) :
    toPolynomial (Zeta7Native.mulAffine a b p) =
      (C a + X * C b) * toPolynomial p := by
  rw [Zeta7Native.mulAffine, toPolynomial_add]
  change toPolynomial (Zeta7Native.scalePoly a p) +
    (C 0 + X * toPolynomial (Zeta7Native.scalePoly b p)) =
      (C a + X * C b) * toPolynomial p
  simp only [toPolynomial_scale, map_zero]
  ring

theorem toPolynomial_sumPolyFin (n : Nat)
    (f : Fin n → Zeta7Native.RatPolynomial) :
    toPolynomial (Zeta7Native.sumPolyFin n f) = ∑ i : Fin n, toPolynomial (f i) := by
  induction n with
  | zero => simp [Zeta7Native.sumPolyFin, toPolynomial]
  | succ n ih =>
      rw [Zeta7Native.sumPolyFin, toPolynomial_add, Fin.sum_univ_succ, ih]

theorem affineDet_toPolynomial (n : Nat) (A B : Zeta7Native.RatMatrix n) :
    toPolynomial (Zeta7Native.affineDet n A B) =
      Matrix.det (fun i j : Fin n => C (A i j) + X * C (B i j)) := by
  induction n with
  | zero => simp [Zeta7Native.affineDet, toPolynomial, Matrix.det_fin_zero]
  | succ n ih =>
      rw [Zeta7Native.affineDet, toPolynomial_sumPolyFin, Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [toPolynomial_scale, toPolynomial_mulAffine, ih]
      have hminor :
          (fun i l : Fin n => C (Zeta7Native.minorMatrix A j i l) +
            X * C (Zeta7Native.minorMatrix B j i l)) =
          ((fun i l : Fin (n + 1) => C (A i l) + X * C (B i l)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ[X]).submatrix Fin.succ j.succAbove :=
        rfl
      rw [hminor]
      simp only [map_pow, map_neg, map_one]
      ring

/-- Exact same affine determinant, using the existing slope/intercept data. -/
theorem native_affine_moment_det_eq {h : Nat} (W : ℚ[X]) (poles : Fin h → Nat) :
    toPolynomial (Zeta7Native.affineDet h
      (AffineMomentDeterminant.interceptMatrix W poles)
      (AffineMomentDeterminant.slopeMatrix W poles)) =
        AffineMomentDeterminant.momentDeterminant W poles := by
  rw [affineDet_toPolynomial, AffineMomentDeterminant.momentDeterminant]
  apply congrArg Matrix.det
  funext i j
  rw [AffineMomentDeterminant.momentPolynomialMatrix_apply]
  simp only [AffineMomentDeterminant.interceptMatrix, AffineMomentDeterminant.slopeMatrix]
  rw [add_comm]

end Zeta7Spine.NativeMomentCompatibility
