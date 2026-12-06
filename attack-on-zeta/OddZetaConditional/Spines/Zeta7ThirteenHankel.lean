import Mathlib.Data.Fin.Rev
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# The reduced thirteen by thirteen Hankel determinant

This module isolates a finite arithmetic edge of the external-q = 13
calculation. The explicit residue sequence is 10, 1, and 11 at indices
0, 6, and 12, respectively, and zero elsewhere. Its thirteen by thirteen
Hankel matrix has determinant 11 modulo 13.

The statements below do not identify this matrix with a reduction of the
Bernoulli moment matrix. Polynomial division, moment reduction, and the
valuation of the original rational determinant are separate bridges.

PREPARED_SOURCE: no native elaboration result is attached to this file.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ThirteenHankel

open scoped BigOperators

/-- Reversing the columns of an anti-triangular matrix makes it upper
triangular. The permutation sign is retained for every dimension. -/
theorem det_of_antitriangular {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R)
    (hzero : ∀ i j : Fin n, n ≤ i.val + j.val → M i j = 0) :
    M.det =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) : ℤ) : R) *
        ∏ i : Fin n, M i i.rev := by
  let B : Matrix (Fin n) (Fin n) R := fun i j => M i j.rev
  have htri : B.IsUpperTriangular := by
    intro i j hij
    change M i j.rev = 0
    apply hzero i j.rev
    have hijv : j.val < i.val := hij
    have hj : j.val < n := j.isLt
    rw [Fin.val_rev]
    omega
  have hdetB : B.det = ∏ i : Fin n, M i i.rev :=
    Matrix.det_of_isUpperTriangular htri
  have hback : B.submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) = M := by
    ext i j
    change M i j.rev.rev = M i j
    rw [Fin.rev_rev]
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin n)) B
  rw [hback, hdetB] at hperm
  exact hperm

/-- Reversal on thirteen indices is the product of six transpositions. -/
theorem sign_rev_thirteen :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 13)) = 1 := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 13)) =
      Equiv.swap (0 : Fin 13) 12 * Equiv.swap 1 11 *
        Equiv.swap 2 10 * Equiv.swap 3 9 * Equiv.swap 4 8 *
          Equiv.swap 5 7 := by
    ext i
    fin_cases i <;> decide
  rw [hrev]
  simp only [Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 13) ≠ 12),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 13) ≠ 11),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 13) ≠ 10),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 13) ≠ 9),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 13) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 13) ≠ 7)] <;> norm_num

/-- In dimension thirteen the determinant is the anti-diagonal product. -/
theorem det_thirteen_of_antitriangular {R : Type*} [CommRing R]
    (M : Matrix (Fin 13) (Fin 13) R)
    (hzero : ∀ i j : Fin 13, 13 ≤ i.val + j.val → M i j = 0) :
    M.det = ∏ i : Fin 13, M i i.rev := by
  rw [det_of_antitriangular M hzero, sign_rev_thirteen]
  simp

/-- A constant anti-diagonal gives a thirteenth power, independently of
the entries strictly above that anti-diagonal. -/
theorem det_thirteen_of_antitriangular_constant {R : Type*} [CommRing R]
    (M : Matrix (Fin 13) (Fin 13) R) (a : R)
    (hzero : ∀ i j : Fin 13, 13 ≤ i.val + j.val → M i j = 0)
    (hanti : ∀ i : Fin 13, M i i.rev = a) :
    M.det = a ^ 13 := by
  rw [det_thirteen_of_antitriangular M hzero]
  simp only [hanti, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The explicit integer residue sequence from the finite q = 13 toy. -/
def reducedMoment (n : ℕ) : ℤ :=
  if n = 0 then 10 else if n = 6 then 1 else if n = 12 then 11 else 0

/-- The same explicit Hankel matrix over any commutative ring. -/
def reducedHankel (R : Type*) [CommRing R] :
    Matrix (Fin 13) (Fin 13) R :=
  fun i j => (reducedMoment (i.val + j.val) : R)

theorem reducedHankel_eq_zero_of_antidiagonal_lt {R : Type*} [CommRing R]
    (i j : Fin 13) (hij : 13 ≤ i.val + j.val) :
    reducedHankel R i j = 0 := by
  have h0 : i.val + j.val ≠ 0 := by omega
  have h6 : i.val + j.val ≠ 6 := by omega
  have h12 : i.val + j.val ≠ 12 := by omega
  change (reducedMoment (i.val + j.val) : R) = 0
  simp only [reducedMoment, if_neg h0, if_neg h6, if_neg h12, Int.cast_zero]

theorem reducedHankel_antidiagonal {R : Type*} [CommRing R] (i : Fin 13) :
    reducedHankel R i i.rev = 11 := by
  have hi : i.val + i.rev.val = 12 := Fin.add_rev_cast (n := 12) i
  change (reducedMoment (i.val + i.rev.val) : R) = 11
  rw [hi] <;> norm_num [reducedMoment]

/-- The integer determinant identity also holds after mapping to any
commutative ring. No enumeration of determinant permutations is used. -/
theorem reducedHankel_det (R : Type*) [CommRing R] :
    (reducedHankel R).det = (11 : R) ^ 13 := by
  exact det_thirteen_of_antitriangular_constant (reducedHankel R) 11
    (fun i j hij => reducedHankel_eq_zero_of_antidiagonal_lt i j hij)
    reducedHankel_antidiagonal

/-- The explicit reduced Hankel determinant is 11 modulo 13. -/
theorem reducedHankel_det_mod_thirteen :
    (reducedHankel (ZMod 13)).det = 11 := by
  rw [reducedHankel_det] <;> decide

/-- The finite residue matrix is nonsingular over the field of thirteen
elements. This alone makes no assertion about the unreduced moments. -/
theorem reducedHankel_det_ne_zero :
    (reducedHankel (ZMod 13)).det ≠ 0 := by
  rw [reducedHankel_det_mod_thirteen] <;> decide

/-- Stable matrix name for subsequent integral-matrix reduction bridges. -/
abbrev reducedMatrix13 : Matrix (Fin 13) (Fin 13) (ZMod 13) :=
  reducedHankel (ZMod 13)

theorem det_reducedMatrix13 : reducedMatrix13.det = 11 :=
  reducedHankel_det_mod_thirteen

theorem det_reducedMatrix13_ne_zero : reducedMatrix13.det ≠ 0 :=
  reducedHankel_det_ne_zero

end AttackOnZeta.Zeta7ThirteenHankel
