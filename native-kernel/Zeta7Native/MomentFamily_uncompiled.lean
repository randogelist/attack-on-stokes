import Zeta7Native.CanonicalNormalization_uncompiled
import Zeta7Native.PrimeCost_uncompiled

/-!
Native finite arithmetic for the entire ZETA7 family. No real numbers,
Mathlib primes/factorization, or analytic/research assumptions occur here.
The dimension bound is retained verbatim from the original family.
Prepared source only.
-/

set_option autoImplicit false

namespace Zeta7Native

def weightedMomentFiniteDifferenceCore (order step start : Nat) : Rat :=
  sumRatFin (order + 1) (fun i =>
    (-1 : Rat) ^ (order - i.val) * (chooseCore order i.val : Rat) *
      monomialMomentCore (start + i.val * step))

structure MomentFamilyCore where
  dimension : Nat → Nat
  numerator : Nat → RatPolynomial
  poles : (k : Nat) → Fin (dimension k) → Nat
  dimension_bound : ∀ k : Nat, dimension k ≤ k

namespace MomentFamilyCore

def raw (F : MomentFamilyCore) (k : Nat) : RatPolynomial :=
  momentDeterminantCore (F.numerator k) (F.poles k)

def normalized (F : MomentFamilyCore) (k : Nat) : RatPolynomial :=
  positiveNormalizeCore (F.raw k)

def denominator (F : MomentFamilyCore) (k : Nat) : Nat :=
  commonDenominator (F.normalized k)

/-- Canonical valuation cost at every natural base, with zero at nonprimes. -/
def primeCost (F : MomentFamilyCore) (k p : Nat) : Nat :=
  primeCostCore (F.denominator k) p

def cleared (F : MomentFamilyCore) (k : Nat) : IntPolynomial :=
  clearCoefficients (F.normalized k)

theorem denominator_pos (F : MomentFamilyCore) (k : Nat) :
    0 < F.denominator k := commonDenominator_pos _

theorem le_primeCost_iff (F : MomentFamilyCore) (k p e : Nat)
    (hp : isPrimeCore p = true) :
    e ≤ F.primeCost k p ↔ p ^ e ∣ F.denominator k :=
  le_primeCostCore_iff _ _ _ (F.denominator_pos k) hp

theorem raw_length_le (F : MomentFamilyCore) (k : Nat) :
    (F.raw k).length ≤ k + 1 :=
  Nat.le_trans (momentDeterminantCore_length_le (F.numerator k) (F.poles k))
    (Nat.succ_le_succ (F.dimension_bound k))

theorem normalized_length_le (F : MomentFamilyCore) (k : Nat) :
    (F.normalized k).length ≤ k + 1 := by
  rw [normalized, positiveNormalizeCore_length]
  exact F.raw_length_le k

theorem cleared_length_le (F : MomentFamilyCore) (k : Nat) :
    (F.cleared k).length ≤ k + 1 := by
  rw [cleared, clearCoefficients_length]
  exact F.normalized_length_le k

theorem eval_cleared (F : MomentFamilyCore) (k : Nat) (x : Rat) :
    evalIntegerRat (F.cleared k) x =
      (F.denominator k : Rat) * evalRat (F.normalized k) x :=
  eval_clearCoefficients _ _

theorem cleared_floor (F : MomentFamilyCore) (k : Nat) (a b : Int)
    (hb : 0 < b) (hne : evalIntegerRat (F.cleared k) ((a : Rat) / (b : Rat)) ≠ 0) :
    1 ≤ (evalIntegerRat (F.cleared k) ((a : Rat) / (b : Rat))).abs *
      (b : Rat) ^ k :=
  rational_polynomial_floor_core _ a b k hb (F.cleared_length_le k) hne

theorem cleared_small_contradiction (F : MomentFamilyCore) (k : Nat)
    (a b : Int) (hb : 0 < b)
    (hne : evalIntegerRat (F.cleared k) ((a : Rat) / (b : Rat)) ≠ 0)
    (hsmall : (evalIntegerRat (F.cleared k) ((a : Rat) / (b : Rat))).abs *
      (b : Rat) ^ k < 1) : False :=
  rational_polynomial_small_contradiction _ a b k hb
    (F.cleared_length_le k) hne hsmall

end MomentFamilyCore
end Zeta7Native
