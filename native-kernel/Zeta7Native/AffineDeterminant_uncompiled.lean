import Zeta7Native.FiniteRat_uncompiled

/-!
Core-only affine rational determinant. First-row Laplace expansion gives
a coefficient list for det(A + X B); no Mathlib Matrix or Polynomial.
The empty determinant is one. This exact reference is factorial-time,
not a replacement for a fast fraction-free determinant implementation.
-/

set_option autoImplicit false

namespace Zeta7Native

abbrev RatMatrix (n : Nat) := Fin n → Fin n → Rat

def skipColumn {n : Nat} (j : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.castSucc < j then i.castSucc else i.succ

def minorMatrix {n : Nat} (A : RatMatrix (n + 1)) (j : Fin (n + 1)) :
    RatMatrix n :=
  fun i k => A i.succ (skipColumn j k)

def rationalDet : (n : Nat) → RatMatrix n → Rat
  | 0, _ => 1
  | n + 1, A =>
      sumRatFin (n + 1) (fun j =>
        ((-1 : Rat) ^ j.val * A 0 j) * rationalDet n (minorMatrix A j))

def affineDet : (n : Nat) → RatMatrix n → RatMatrix n → RatPolynomial
  | 0, _, _ => [1]
  | n + 1, A, B =>
      sumPolyFin (n + 1) (fun j =>
        scalePoly ((-1 : Rat) ^ j.val)
          (mulAffine (A 0 j) (B 0 j)
            (affineDet n (minorMatrix A j) (minorMatrix B j))))

/-- A coefficient-list degree bound: degree ≤ n, including trailing zeros. -/
theorem affineDet_length_le (n : Nat) (A B : RatMatrix n) :
    (affineDet n A B).length ≤ n + 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
      rw [affineDet]
      apply length_sumPolyFin_le
      intro j
      rw [length_scalePoly]
      exact length_mulAffine_le _ _ _ (n + 1)
        (ih (minorMatrix A j) (minorMatrix B j))

/-- The native Horner readout agrees with the native scalar determinant. -/
theorem eval_affineDet (n : Nat) (A B : RatMatrix n) (x : Rat) :
    evalRat (affineDet n A B) x =
      rationalDet n (fun i j => A i j + x * B i j) := by
  induction n with
  | zero => simp [affineDet, rationalDet, evalRat_cons, evalRat_nil,
      Rat.mul_zero, Rat.add_zero]
  | succ n ih =>
      rw [affineDet, eval_sumPolyFin, rationalDet]
      apply sumRatFin_congr
      intro j
      simp only [eval_scalePoly, eval_mulAffine, ih, minorMatrix, Rat.mul_assoc]
      rfl

theorem eval_affineDet_zero (n : Nat) (A B : RatMatrix n) :
    evalRat (affineDet n A B) 0 = rationalDet n A := by
  rw [eval_affineDet]
  apply congrArg (rationalDet n)
  funext i j
  simp only [Rat.zero_mul, Rat.add_zero]

end Zeta7Native
