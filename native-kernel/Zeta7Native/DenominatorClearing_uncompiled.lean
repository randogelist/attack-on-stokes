import Zeta7Native.FinitePolynomial_uncompiled
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# N01: rational denominator clearing and lattice spacing

Core-only candidate. The original zeta-seven real-polynomial theorem is
unchanged. Transfer to Mathlib polynomials and the eventual native real
completion remains a distinct compatibility proof.
-/

set_option autoImplicit false

namespace Zeta7Native

/-- Evaluate integer coefficients at a core rational argument. -/
def evalIntegerRat (p : IntPolynomial) (x : Rat) : Rat :=
  evalRat (p.map fun (c : Int) => (c : Rat)) x

theorem evalIntegerRat_nil (x : Rat) :
    evalIntegerRat [] x = 0 := rfl

theorem evalIntegerRat_cons (c : Int) (p : IntPolynomial) (x : Rat) :
    evalIntegerRat (c :: p) x = (c : Rat) + x * evalIntegerRat p x := rfl

private theorem rotate_factors (x y z w : Rat) :
    (x * y) * (z * w) = (x * w) * (y * z) := by
  calc
    (x * y) * (z * w) = x * (y * (z * w)) := Rat.mul_assoc _ _ _
    _ = x * ((y * z) * w) :=
      congrArg (fun t : Rat => x * t) (Rat.mul_assoc y z w).symm
    _ = x * (w * (y * z)) :=
      congrArg (fun t : Rat => x * t) (Rat.mul_comm (y * z) w)
    _ = (x * w) * (y * z) := (Rat.mul_assoc _ _ _).symm

/-- Exact denominator clearing for the existing scaledEval recurrence.
Length at most k+1 is the coefficient-list counterpart of degree at most k. -/
theorem scaledEval_eq_rational (p : IntPolynomial) (a b : Int) (k : Nat)
    (hb : b ≠ 0) (hdegree : p.length ≤ k + 1) :
    evalIntegerRat p ((a : Rat) / (b : Rat)) * (b : Rat) ^ k =
      (scaledEval p a b k : Rat) := by
  have hbR : (b : Rat) ≠ 0 := by
    intro h
    exact hb (Rat.intCast_eq_zero_iff.mp h)
  induction p generalizing k with
  | nil =>
      simp [evalIntegerRat_nil, scaledEval, Rat.zero_mul, Rat.intCast_zero]
  | cons c p ih =>
      cases k with
      | zero =>
          cases p with
          | nil =>
              simp [evalIntegerRat_cons, evalIntegerRat_nil, scaledEval,
                Rat.mul_zero, Rat.add_zero, Rat.mul_one, Rat.pow_zero,
                Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow]
          | cons d q =>
              simp only [List.length_cons] at hdegree
              omega
      | succ k =>
          have htail : p.length ≤ k + 1 := by
            simp only [List.length_cons] at hdegree
            omega
          calc
            evalIntegerRat (c :: p) ((a : Rat) / (b : Rat)) *
                (b : Rat) ^ (k + 1) =
              (c : Rat) * (b : Rat) ^ (k + 1) +
                (((a : Rat) / (b : Rat)) *
                  evalIntegerRat p ((a : Rat) / (b : Rat))) *
                    (b : Rat) ^ (k + 1) := by
                      rw [evalIntegerRat_cons, Rat.add_mul]
            _ = (c : Rat) * (b : Rat) ^ (k + 1) +
                  (a : Rat) *
                    (evalIntegerRat p ((a : Rat) / (b : Rat)) *
                      (b : Rat) ^ k) := by
                have h :
                    (((a : Rat) / (b : Rat)) *
                      evalIntegerRat p ((a : Rat) / (b : Rat))) *
                        (b : Rat) ^ (k + 1) =
                    (a : Rat) *
                      (evalIntegerRat p ((a : Rat) / (b : Rat)) *
                        (b : Rat) ^ k) := by
                  rw [Rat.pow_succ]
                  calc
                    (((a : Rat) / (b : Rat)) *
                      evalIntegerRat p ((a : Rat) / (b : Rat))) *
                        ((b : Rat) ^ k * (b : Rat)) =
                      (((a : Rat) / (b : Rat)) * (b : Rat)) *
                        (evalIntegerRat p ((a : Rat) / (b : Rat)) *
                          (b : Rat) ^ k) := rotate_factors _ _ _ _
                    _ = (a : Rat) *
                          (evalIntegerRat p ((a : Rat) / (b : Rat)) *
                            (b : Rat) ^ k) := by
                          rw [Rat.div_mul_cancel hbR]
                rw [h]
            _ = (c : Rat) * (b : Rat) ^ (k + 1) +
                  (a : Rat) * (scaledEval p a b k : Rat) := by
                rw [ih k htail]
            _ = (scaledEval (c :: p) a b (k + 1) : Rat) := by
                simp [scaledEval, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow]

/-- A nonzero rational polynomial readout has a nonzero integer numerator. -/
theorem scaledEval_natAbs_ge_one (p : IntPolynomial) (a b : Int) (k : Nat)
    (hb : 0 < b) (hdegree : p.length ≤ k + 1)
    (hne : evalIntegerRat p ((a : Rat) / (b : Rat)) ≠ 0) :
    1 ≤ (scaledEval p a b k).natAbs := by
  have hpos : (0 : Rat) < (b : Rat) ^ k :=
    Rat.pow_pos (Rat.intCast_pos.mpr hb)
  have heq := scaledEval_eq_rational p a b k (Int.ne_of_gt hb) hdegree
  have hn : scaledEval p a b k ≠ 0 := by
    intro hz
    rw [hz, Rat.intCast_zero] at heq
    rcases Rat.mul_eq_zero.mp heq with hv | hd
    · exact hne hv
    · exact Rat.ne_of_gt hpos hd
  exact Nat.one_le_of_lt (Int.natAbs_pos.mpr hn)

private theorem abs_cast_int (z : Int) :
    (z : Rat).abs = (z.natAbs : Rat) := by
  by_cases hz : 0 ≤ z
  · rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr hz), ← Rat.intCast_natCast]
    exact congrArg (fun n : Int => (n : Rat))
      (Int.ofNat_natAbs_of_nonneg hz).symm
  · have hn : z ≤ 0 := Int.le_of_lt (Int.not_le.mp hz)
    rw [Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr hn),
      ← Rat.intCast_neg, ← Rat.intCast_natCast]
    exact congrArg (fun n : Int => (n : Rat))
      (Int.ofNat_natAbs_of_nonpos hn).symm

private theorem abs_mul_nonnegative (x y : Rat) (hy : 0 ≤ y) :
    (x * y).abs = x.abs * y := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hn : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have hxy : x * y ≤ 0 := by
      simpa only [Rat.zero_mul] using Rat.mul_le_mul_of_nonneg_right hn hy
    rw [Rat.abs_of_nonpos hn, Rat.abs_of_nonpos hxy, Rat.neg_mul]

/-- Exact rational lattice floor, using only the pinned Lean core. -/
theorem rational_polynomial_floor_core (p : IntPolynomial) (a b : Int) (k : Nat)
    (hb : 0 < b) (hdegree : p.length ≤ k + 1)
    (hne : evalIntegerRat p ((a : Rat) / (b : Rat)) ≠ 0) :
    1 ≤ (evalIntegerRat p ((a : Rat) / (b : Rat))).abs * (b : Rat) ^ k := by
  have heq := scaledEval_eq_rational p a b k (Int.ne_of_gt hb) hdegree
  have hfloor : (1 : Rat) ≤ ((scaledEval p a b k).natAbs : Rat) :=
    Rat.natCast_le_natCast.mpr (scaledEval_natAbs_ge_one p a b k hb hdegree hne)
  calc
    (1 : Rat) ≤ ((scaledEval p a b k).natAbs : Rat) := hfloor
    _ = (scaledEval p a b k : Rat).abs := (abs_cast_int _).symm
    _ = (evalIntegerRat p ((a : Rat) / (b : Rat))).abs * (b : Rat) ^ k := by
      rw [← heq, abs_mul_nonnegative _ _ (Rat.pow_nonneg
        (Rat.intCast_nonneg.mpr (Int.le_of_lt hb)))]

/-- The nonzero lattice floor and a strict subunit readout cannot coexist. -/
theorem rational_polynomial_small_contradiction
    (p : IntPolynomial) (a b : Int) (k : Nat)
    (hb : 0 < b) (hdegree : p.length ≤ k + 1)
    (hne : evalIntegerRat p ((a : Rat) / (b : Rat)) ≠ 0)
    (hsmall : (evalIntegerRat p ((a : Rat) / (b : Rat))).abs *
      (b : Rat) ^ k < 1) : False :=
  (Rat.not_lt.mpr (rational_polynomial_floor_core p a b k hb hdegree hne)) hsmall

end Zeta7Native
