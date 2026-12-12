import KTheta6N.Spine.P3Small

/-!
Exact elementary factors for the concrete small-prime matrix scaling.
These proof candidates have not been compiled or audited. The file contains
a candidate proof of the finite-product identity; entry bounds remain open.
-/

namespace KTheta.Phase4Factor

open Polynomial
open scoped BigOperators

noncomputable section

/-- A nonzero row contributes exactly the factorial square occurring in
the frozen normalization, with the alternating sign canceled. -/
theorem rowCoefficient_sq (i : ℕ) (hi : i ≠ 0) :
    (Phase3Small.rowCoefficient i)^2 =
      4 / ((Nat.factorial (2*i) : ℚ)^2) := by
  have hs : ((-1 : ℚ)^i)^2 = 1 := by
    calc
      ((-1 : ℚ)^i)^2 = ((-1 : ℚ)^2)^i := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by norm_num
  norm_num [Phase3Small.rowCoefficient, hi, div_pow, mul_pow, hs]

/-- The constant prefactor raised to the matrix dimension is exactly the
factorial quotient appearing in the scale. -/
theorem entryScale_pow (n : ℕ) :
    (Phase3Small.entryScale n)^(6*n) =
      (Nat.factorial (8*n) : ℚ)^(12*n) /
        (Nat.factorial n : ℚ)^(60*n) := by
  simp only [Phase3Small.entryScale, div_pow, ← pow_mul]
  congr 1 <;> congr 1 <;> omega

/-- The polynomial-valued scale condition is exactly a single rational
factorial-product equality.  No estimates or nonzero assumptions are needed. -/
theorem scale_product_iff (n : ℕ) :
    ((∏ i : Fin (6*n), C (Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val)) *
      (∏ i : Fin (6*n), C (Phase3Small.rowCoefficient i.val)) = C (Family.scale n)) ↔
    (Phase3Small.entryScale n)^(6*n) *
      (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val)^2 = Family.scale n := by
  have hp :
      (∏ i : Fin (6*n), Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val) *
        (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val) =
      (Phase3Small.entryScale n)^(6*n) *
        (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val)^2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  constructor
  · intro h
    have hc : C ((∏ i : Fin (6*n), Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val) *
        (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val)) = C (Family.scale n) := by
      simpa only [map_mul, map_prod] using h
    have hr := Polynomial.C_injective hc
    simpa only [hp] using hr
  · intro h
    have hr : (∏ i : Fin (6*n), Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val) *
        (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val) = Family.scale n := by
      simpa only [hp] using h
    have hc := congrArg (fun z : ℚ => C z) hr
    simpa only [map_mul, map_prod] using hc

/-- The sole remaining product identity is the square of the row-factor
product.  The displayed identity remains an explicit hypothesis here. -/
theorem scale_product_of_row_factorial (n : ℕ)
    (hprod : (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val)^2 =
      (4 : ℚ)^(6*n-1) /
        (∏ j ∈ Finset.Ico 1 (6*n), (Nat.factorial (2*j) : ℚ)^2)) :
    (∏ i : Fin (6*n), C (Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val)) *
      (∏ i : Fin (6*n), C (Phase3Small.rowCoefficient i.val)) = C (Family.scale n) := by
  rw [scale_product_iff, entryScale_pow, hprod, Family.scale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Product of all row factors, with the zero row separated from the
positive indices.  This is the finite factorial identity needed by the
concrete small-prime matrix. -/
theorem row_factorial_product (n : ℕ) :
    (∏ i : Fin (6*n), Phase3Small.rowCoefficient i.val)^2 =
      (4 : ℚ)^(6*n-1) /
        (∏ j ∈ Finset.Ico 1 (6*n), (Nat.factorial (2*j) : ℚ)^2) := by
  by_cases hn : n = 0
  · subst n
    simp [Phase3Small.rowCoefficient]
  have hrange : Finset.range (6*n) = insert 0 (Finset.Ico 1 (6*n)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hzero : (Phase3Small.rowCoefficient 0)^2 = 1 := by
    norm_num [Phase3Small.rowCoefficient]
  rw [← Finset.prod_pow,
    Fin.prod_univ_eq_prod_range (fun j : ℕ => (Phase3Small.rowCoefficient j)^2) (6*n), hrange,
    Finset.prod_insert (by simp), hzero, one_mul]
  calc
    (∏ j ∈ Finset.Ico 1 (6*n), (Phase3Small.rowCoefficient j)^2) =
        ∏ j ∈ Finset.Ico 1 (6*n),
          (4 : ℚ) / (Nat.factorial (2*j) : ℚ)^2 := by
            apply Finset.prod_congr rfl
            intro j hj
            exact rowCoefficient_sq j (by have := (Finset.mem_Ico.mp hj).1; omega)
    _ = (4 : ℚ)^(6*n-1) /
        (∏ j ∈ Finset.Ico 1 (6*n), (Nat.factorial (2*j) : ℚ)^2) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]

/-- Unconditional normalization identity for the concrete small-prime
matrix. The p-adic entry estimates remain a separate obligation. -/
theorem concrete_scale (n : ℕ) :
    (∏ i : Fin (6*n), C (Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val)) *
      (∏ i : Fin (6*n), C (Phase3Small.rowCoefficient i.val)) = C (Family.scale n) :=
  scale_product_of_row_factorial n (row_factorial_product n)

/-- The zero-dimensional case of the concrete scaling is an empty product. -/
theorem concrete_scale_zero :
    (∏ i : Fin (6*0), C (Phase3Small.entryScale 0 * Phase3Small.rowCoefficient i.val)) *
      (∏ i : Fin (6*0), C (Phase3Small.rowCoefficient i.val)) = C (Family.scale 0) := by
  simp [Family.scale]

end
end KTheta.Phase4Factor
