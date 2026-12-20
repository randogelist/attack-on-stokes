import Zeta7Spine.L1RNG.DenominatorTemplate_uncompiled
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
E10. All-power local denominator bound from a bordered rank factorization.

Work over rational polynomial matrices. An auxiliary column with depth b
costs precisely b at the selected prime, not b times the full matrix size.
The common clearing multiplier for the bordered entries is p-unit.
The signed Schur determinant must equal the actual normalized moment
polynomial. This theorem does not construct such factorizations for all
scales of any seed. Prepared source, uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.BorderedRankTemplate

/-- All reduced coefficient denominators of the polynomial matrix are
units at p, expressed using the canonical entry denominator. -/
def IntegralAt {ι κ : Type*} (p : ℕ) (M : Matrix ι κ ℚ[X]) : Prop :=
  ∀ i j, (CanonicalNormalization.denominator (M i j)).factorization p = 0

def clearEntry (d : ℕ) (P : ℚ[X]) : ℤ[X] :=
  C ((d / CanonicalNormalization.denominator P : ℕ) : ℤ) *
    CanonicalNormalization.integerPolynomial P

theorem map_clearEntry (d : ℕ) (P : ℚ[X])
    (hd : CanonicalNormalization.denominator P ∣ d) :
    (clearEntry d P).map (Int.castRingHom ℚ) = C (d : ℚ) * P := by
  calc
    _ = C ((d / CanonicalNormalization.denominator P : ℕ) : ℚ) *
        (C (CanonicalNormalization.denominator P : ℚ) * P) := by
      rw [clearEntry, Polynomial.map_mul, Polynomial.map_C,
        CanonicalNormalization.map_integerPolynomial]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
    _ = _ := by
      rw [← mul_assoc, ← Polynomial.C_mul, ← Nat.cast_mul,
        Nat.div_mul_cancel hd]

/-- A common positive entry clearer. A product, rather than an LCM, is
sufficient here because every constituent is p-unit. -/
def entryProduct {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ[X]) : ℕ :=
  ∏ ij : ι × ι, CanonicalNormalization.denominator (M ij.1 ij.2)

theorem entryProduct_pos {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℚ[X]) : 0 < entryProduct M := by
  unfold entryProduct
  exact Finset.prod_pos fun ij _ =>
    CanonicalNormalization.denominator_pos (M ij.1 ij.2)

theorem entryProduct_dvd {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℚ[X]) (i j : ι) :
    CanonicalNormalization.denominator (M i j) ∣ entryProduct M :=
  Finset.dvd_prod_of_mem
    (fun ij : ι × ι => CanonicalNormalization.denominator (M ij.1 ij.2))
    (Finset.mem_univ (i, j))

theorem entryProduct_unit {ι : Type*} [Fintype ι]
    (p : ℕ) (M : Matrix ι ι ℚ[X]) (h : IntegralAt p M) :
    (entryProduct M).factorization p = 0 := by
  unfold entryProduct
  rw [Nat.factorization_prod_apply (fun ij _ =>
    (CanonicalNormalization.denominator_pos (M ij.1 ij.2)).ne')]
  exact Finset.sum_eq_zero (fun ij _ => h ij.1 ij.2)

/-- An integral-at-p matrix has a determinant clearer with zero p-cost.
The constructed integer polynomial is a genuine determinant, not a
postulated list of coefficients. -/
theorem determinant_unit_clearer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (M : Matrix ι ι ℚ[X]) (h : IntegralAt p M) :
    ∃ d : ℕ, 0 < d ∧ d.factorization p = 0 ∧
      ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = C (d : ℚ) * M.det := by
  let d := entryProduct M
  let N : Matrix ι ι ℤ[X] := Matrix.of fun i j => clearEntry d (M i j)
  let f : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hd : 0 < d := entryProduct_pos M
  have hp : d.factorization p = 0 := entryProduct_unit p M h
  have hmap : f.mapMatrix N = C (d : ℚ) • M := by
    apply Matrix.ext
    intro i j
    change (clearEntry d (M i j)).map (Int.castRingHom ℚ) =
      C (d : ℚ) * M i j
    exact map_clearEntry d (M i j) (entryProduct_dvd M i j)
  refine ⟨d ^ Fintype.card ι, pow_pos hd _, ?_, N.det, ?_⟩
  · simp [Nat.factorization_pow, Finsupp.smul_apply, hp]
  · change f N.det = C ((d ^ Fintype.card ι : ℕ) : ℚ) * M.det
    rw [RingHom.map_det, hmap, Matrix.det_smul, Nat.cast_pow, map_pow]

/-- Explicit Schur identity via unit-determinant block elimination.
No analytic inverse of the moment pencil is needed. -/
theorem det_border {h r : ℕ}
    (A : Matrix (Fin h) (Fin h) ℚ[X])
    (U : Matrix (Fin h) (Fin r) ℚ[X])
    (V : Matrix (Fin r) (Fin h) ℚ[X])
    (D E : Matrix (Fin r) (Fin r) ℚ[X])
    (hED : E * D = 1) :
    (Matrix.fromBlocks A U V D).det = D.det * (A - U * E * V).det := by
  let L : Matrix (Fin h ⊕ Fin r) (Fin h ⊕ Fin r) ℚ[X] :=
    Matrix.fromBlocks 1 (-(U * E)) 0 1
  have hL : L.det = 1 := by simp [L]
  have hmul : L * Matrix.fromBlocks A U V D =
      Matrix.fromBlocks (A - U * E * V) 0 V D := by
    simp [L, Matrix.fromBlocks_multiply, Matrix.mul_assoc, hED,
      sub_eq_add_neg]
  calc
    _ = (L * Matrix.fromBlocks A U V D).det := by
      rw [Matrix.det_mul, hL, one_mul]
    _ = _ := by rw [hmul, Matrix.det_fromBlocks_zero₁₂, mul_comm]

def powerBlock {r : ℕ} (p : ℕ) (depth : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) ℚ[X] :=
  Matrix.diagonal fun i => C ((p ^ depth i : ℕ) : ℚ)

def inverseBlock {r : ℕ} (p : ℕ) (depth : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) ℚ[X] :=
  Matrix.diagonal fun i => C (((p ^ depth i : ℕ) : ℚ)⁻¹)

theorem inverseBlock_mul {r : ℕ} {p : ℕ} (hp : Nat.Prime p)
    (depth : Fin r → ℕ) :
    inverseBlock p depth * powerBlock p depth = 1 := by
  rw [inverseBlock, powerBlock, Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin r =>
      C (((p ^ depth i : ℕ) : ℚ)⁻¹) * C ((p ^ depth i : ℕ) : ℚ)) =
      (fun _ : Fin r => (1 : ℚ[X])) := by
    funext i
    have hn : ((p ^ depth i : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (depth i) hp.ne_zero
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hn, map_one]
  rw [h, Matrix.diagonal_one]

def auxiliaryClearer {r : ℕ} (p : ℕ) (depth : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, p ^ depth i

theorem auxiliaryClearer_pos {r : ℕ} {p : ℕ} (hp : Nat.Prime p)
    (depth : Fin r → ℕ) : 0 < auxiliaryClearer p depth := by
  unfold auxiliaryClearer
  exact Finset.prod_pos (fun i _ => pow_pos hp.pos _)

theorem auxiliaryClearer_cost {r : ℕ} {p : ℕ} (hp : Nat.Prime p)
    (depth : Fin r → ℕ) :
    (auxiliaryClearer p depth).factorization p = ∑ i : Fin r, depth i := by
  unfold auxiliaryClearer
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero (depth i) hp.ne_zero)]
  exact Finset.sum_congr rfl (fun i _ => Nat.factorization_pow_self hp)

theorem det_powerBlock {r : ℕ} (p : ℕ) (depth : Fin r → ℕ) :
    (powerBlock p depth).det = C (auxiliaryClearer p depth : ℚ) := by
  simp only [powerBlock, Matrix.det_diagonal, auxiliaryClearer, Nat.cast_prod, map_prod]

theorem constant_integral (p n : ℕ) :
    (CanonicalNormalization.denominator (C (n : ℚ))).factorization p = 0 := by
  have hd : CanonicalNormalization.denominator (C (n : ℚ)) ∣ 1 :=
    CanonicalNormalization.denominator_dvd_of_map_eq (C (n : ℚ)) 1
      (C (n : ℤ)) (by decide) (by simp)
  have heq : CanonicalNormalization.denominator (C (n : ℚ)) = 1 :=
    Nat.dvd_one.mp hd
  rw [heq]
  simp

theorem powerBlock_integral {r : ℕ} (p : ℕ) (depth : Fin r → ℕ) :
    IntegralAt p (powerBlock p depth) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [powerBlock] using constant_integral p (p ^ depth i)
  · simpa [powerBlock, Matrix.diagonal_apply, hij] using constant_integral p 0

theorem border_integral {h r : ℕ} (p : ℕ)
    (A : Matrix (Fin h) (Fin h) ℚ[X])
    (U : Matrix (Fin h) (Fin r) ℚ[X])
    (V : Matrix (Fin r) (Fin h) ℚ[X])
    (depth : Fin r → ℕ)
    (hA : IntegralAt p A) (hU : IntegralAt p U) (hV : IntegralAt p V) :
    IntegralAt p (Matrix.fromBlocks A U V (powerBlock p depth)) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hA i j
    | inr j => exact hU i j
  | inr i =>
    cases j with
    | inl j => exact hV i j
    | inr j => exact powerBlock_integral p depth i j

/-- One finite border encodes all rank layers at a chosen scale and prime.
A column of depth b is one auxiliary direction; b repeated r times
represents a rank-r, depth-b correction. The budget counts all directions.
Both signs of the characteristic determinant are admitted. -/
structure Certificate (F : MomentFamily) (k p B : ℕ) where
  size : ℕ
  A : Matrix (Fin (F.dimension k)) (Fin (F.dimension k)) ℚ[X]
  U : Matrix (Fin (F.dimension k)) (Fin size) ℚ[X]
  V : Matrix (Fin size) (Fin (F.dimension k)) ℚ[X]
  depth : Fin size → ℕ
  A_integral : IntegralAt p A
  U_integral : IntegralAt p U
  V_integral : IntegralAt p V
  depth_budget : (∑ i : Fin size, depth i) ≤ B
  determinant_identity :
    (A - U * inverseBlock p depth * V).det = F.normalized k ∨
      (A - U * inverseBlock p depth * V).det = -(F.normalized k)

theorem Certificate.sound {F : MomentFamily} {k p B : ℕ}
    (hp : Nat.Prime p) (c : Certificate F k p B) : F.cost k p ≤ B := by
  let M := Matrix.fromBlocks c.A c.U c.V (powerBlock p c.depth)
  obtain ⟨d, hd, hdp, Q, hQ⟩ := determinant_unit_clearer p M
    (border_integral p c.A c.U c.V c.depth c.A_integral c.U_integral c.V_integral)
  let e := auxiliaryClearer p c.depth
  have he : 0 < e := auxiliaryClearer_pos hp c.depth
  have hprod : 0 < d * e := Nat.mul_pos hd he
  have hbudget : (d * e).factorization p ≤ B := by
    rw [Nat.factorization_mul hd.ne' he.ne', Finsupp.add_apply, hdp, zero_add]
    change (auxiliaryClearer p c.depth).factorization p ≤ B
    rw [auxiliaryClearer_cost hp c.depth]
    exact c.depth_budget
  have hdet : M.det =
      C (e : ℚ) * (c.A - c.U * inverseBlock p c.depth * c.V).det := by
    dsimp only [M]
    rw [det_border c.A c.U c.V _ _ (inverseBlock_mul hp c.depth),
      det_powerBlock]
  have hc : Q.map (Int.castRingHom ℚ) =
      C ((d * e : ℕ) : ℚ) * (c.A - c.U * inverseBlock p c.depth * c.V).det := by
    rw [hQ, hdet, ← mul_assoc, ← Polynomial.C_mul, Nat.cast_mul]
  rcases c.determinant_identity with h | h
  · rw [h] at hc
    exact DenominatorTemplate.actual_cost_le_of_clearer F k p B (d * e) Q
      hprod hc hbudget
  · have hneg : (-Q).map (Int.castRingHom ℚ) =
        C ((d * e : ℕ) : ℚ) * F.normalized k := by
      rw [Polynomial.map_neg, hc, h, mul_neg, neg_neg]
    exact DenominatorTemplate.actual_cost_le_of_clearer F k p B (d * e) (-Q)
      hprod hneg hbudget

end Zeta7Spine.L1RNG.BorderedRankTemplate
