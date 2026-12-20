import Zeta7Spine.L1RNG.CharacteristicPencil_uncompiled
import Zeta7Spine.L1RNG.BorderedRankTemplate_uncompiled

/-!
E13. Construct a finite bordered certificate from exact column LCMs.
For each column, clear precisely the p-primary part of its common
coefficient denominator. The remaining entry clearer has zero p-cost.
The construction is total for every square rational-polynomial pencil.
It makes no claim that its cost is asymptotically small or optimal.
Prepared B-Tier source; uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.ColumnDepthTemplate

open BorderedRankTemplate

def columnDenominator {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (j : Fin h) : ℕ :=
  (Finset.univ : Finset (Fin h)).lcm (fun i => CanonicalNormalization.denominator (M i j))

theorem columnDenominator_pos {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (j : Fin h) : 0 < columnDenominator M j := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ =>
    (CanonicalNormalization.denominator_pos (M i j)).ne')

theorem columnDenominator_dvd {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (i j : Fin h) :
    CanonicalNormalization.denominator (M i j) ∣ columnDenominator M j :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- The LCM exponent is the least uniform coefficient-denominator cap
for this column. This is a local statement, not a determinant lower bound. -/
theorem depth_le_iff {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (j : Fin h) (p b : ℕ) :
    (columnDenominator M j).factorization p ≤ b ↔
      ∀ i : Fin h, (CanonicalNormalization.denominator (M i j)).factorization p ≤ b := by
  constructor
  · intro hb i
    have hdiv := columnDenominator_dvd M i j
    have hc := (Nat.factorization_le_iff_dvd
      (CanonicalNormalization.denominator_pos (M i j)).ne'
      (columnDenominator_pos M j).ne').mpr hdiv
    exact (hc p).trans hb
  · intro hb
    classical
    -- Generalize the existing finite LCM estimate from natural indices
    -- using the column's Fin index via its range, or use LCM induction.
    have hfinite :
        ∀ I : Finset (Fin h),
          (I.lcm (fun i => CanonicalNormalization.denominator (M i j))).factorization p ≤ b := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | insert i I hi ih =>
        have hn : (I.lcm (fun a =>
            CanonicalNormalization.denominator (M a j))) ≠ 0 :=
          Finset.lcm_ne_zero_iff.mpr (fun a _ =>
            (CanonicalNormalization.denominator_pos (M a j)).ne')
        rw [Finset.lcm_insert]
        change ((CanonicalNormalization.denominator (M i j)).lcm
          (I.lcm (fun a => CanonicalNormalization.denominator (M a j)))).factorization p ≤ b
        rw [Nat.factorization_lcm
          (CanonicalNormalization.denominator_pos (M i j)).ne' hn,
          Finsupp.sup_apply]
        exact sup_le (hb i) ih
    exact hfinite Finset.univ

def depth {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (p : ℕ) (j : Fin h) : ℕ :=
  (columnDenominator M j).factorization p

def totalDepth {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (p : ℕ) : ℕ :=
  ∑ j : Fin h, depth M p j

def scaled {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (p : ℕ) : Matrix (Fin h) (Fin h) ℚ[X] :=
  M * powerBlock p (depth M p)

theorem scaled_integral {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (p : ℕ) (hp : Nat.Prime p) :
    IntegralAt p (scaled M p) := by
  intro i j
  let d := columnDenominator M j
  let u := d / p ^ d.factorization p
  have hd : 0 < d := columnDenominator_pos M j
  have hu : 0 < u := Nat.ordCompl_pos p hd.ne'
  have hu0 : u.factorization p = 0 := by
    change (ordCompl[p] d).factorization p = 0
    rw [Nat.factorization_ordCompl]
    simp
  have hsplit : p ^ depth M p j * u = d :=
    Nat.ordProj_mul_ordCompl_eq_self d p
  let Q := clearEntry d (M i j)
  have hQ : Q.map (Int.castRingHom ℚ) = C (d : ℚ) * M i j :=
    map_clearEntry d (M i j) (columnDenominator_dvd M i j)
  have hentry : scaled M p i j = M i j * C ((p ^ depth M p j : ℕ) : ℚ) := by
    rw [scaled, powerBlock, Matrix.mul_diagonal]
  have hcast : (d : ℚ) = ((p ^ depth M p j : ℕ) : ℚ) * (u : ℚ) := by
    exact_mod_cast hsplit.symm
  have hclear : Q.map (Int.castRingHom ℚ) =
      C (u : ℚ) * scaled M p i j := by
    rw [hQ, hentry, hcast, Polynomial.C_mul]
    ring
  have hdiv := CanonicalNormalization.denominator_dvd_of_map_eq
    (scaled M p i j) u Q hu hclear
  have hc := (Nat.factorization_le_iff_dvd
    (CanonicalNormalization.denominator_pos (scaled M p i j)).ne'
    hu.ne').mpr hdiv
  have hle := hc p
  rw [hu0] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem integerConstant_integral (p : ℕ) (n : ℤ) :
    (CanonicalNormalization.denominator (C (n : ℚ))).factorization p = 0 := by
  have hd : CanonicalNormalization.denominator (C (n : ℚ)) ∣ 1 :=
    CanonicalNormalization.denominator_dvd_of_map_eq (C (n : ℚ)) 1
      (C n) (by decide) (by simp)
  have h : CanonicalNormalization.denominator (C (n : ℚ)) = 1 :=
    Nat.dvd_one.mp hd
  rw [h]
  simp

theorem zero_integral (h p : ℕ) :
    IntegralAt p (0 : Matrix (Fin h) (Fin h) ℚ[X]) := by
  intro i j
  simpa using integerConstant_integral p 0

theorem negativeIdentity_integral (h p : ℕ) :
    IntegralAt p (-1 : Matrix (Fin h) (Fin h) ℚ[X]) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.one_apply] using integerConstant_integral p (-1)
  · simpa [Matrix.one_apply, hij] using integerConstant_integral p 0

theorem power_mul_inverse {h : ℕ} {p : ℕ} (hp : Nat.Prime p)
    (b : Fin h → ℕ) :
    powerBlock p b * inverseBlock p b = 1 := by
  have hcomm : powerBlock p b * inverseBlock p b =
      inverseBlock p b * powerBlock p b := by
    simp [powerBlock, inverseBlock, Matrix.diagonal_mul_diagonal, mul_comm]
  rw [hcomm, inverseBlock_mul hp b]

theorem schur_eq {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    {p : ℕ} (hp : Nat.Prime p) :
    (0 : Matrix (Fin h) (Fin h) ℚ[X]) -
      scaled M p * inverseBlock p (depth M p) * (-1) = M := by
  have hcancel : scaled M p * inverseBlock p (depth M p) = M := by
    rw [scaled, Matrix.mul_assoc, power_mul_inverse hp, mul_one]
  rw [hcancel, Matrix.mul_neg, mul_one, sub_neg_eq_add, zero_add]

/-- The actual border is generated, rather than supplied as arbitrary
matrices or as an unsupported determinant identity. -/
def certificate (F : MomentFamily) (k p B : ℕ)
    (M : Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ[X])
    (hp : Nat.Prime p)
    (hdet : M.det = F.normalized k ∨ M.det = -(F.normalized k))
    (hcost : totalDepth M p ≤ B) :
    BorderedRankTemplate.Certificate F k p B where
  size := F.dimension k
  A := 0
  U := scaled M p
  V := -1
  depth := depth M p
  A_integral := zero_integral _ _
  U_integral := scaled_integral M p hp
  V_integral := negativeIdentity_integral _ _
  depth_budget := hcost
  determinant_identity := by
    rw [schur_eq M hp]
    exact hdet

theorem actual_cost_le_totalDepth (F : MomentFamily) (k p : ℕ)
    (M : Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ[X])
    (hp : Nat.Prime p)
    (hdet : M.det = F.normalized k ∨ M.det = -(F.normalized k)) :
    F.cost k p ≤ totalDepth M p :=
  (certificate F k p (totalDepth M p) M hp hdet le_rfl).sound hp

end Zeta7Spine.L1RNG.ColumnDepthTemplate
