import BUGEAUD_DURAND.ComplexCharacter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Port of the native-compiled FRONTIER_WITNESS.Spine.DFT donor,
source 9fe46ef0cc1461751fdbd377aed9e742bac09892 (Leaner-01 PASS run 51715049392).
Only the namespace and dependency root change. Orthogonality on a translated
uniform grid with no separation or arithmetic hypothesis. -/

noncomputable section
namespace BugeaudDurand.PrimeDFT
open scoped Matrix

/-- Sampling matrix. The row index selects a point and the column a mode. -/
def fourier {d : ℕ} (t : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j m => (↑(Real.sqrt (d : ℝ)) : ℂ)⁻¹ *
    Complex.exp (↑(2 * Real.pi * (m.val : ℝ) * t j) * Complex.I)

/-- A translate of the mesh of width 1/d. -/
def grid (d : ℕ) (u : ℝ) : Fin d → ℝ :=
  fun j => (j.val : ℝ) / (d : ℝ) + u

private def freqGap {d : ℕ} (m n : Fin d) : ℂ :=
  2 * Real.pi * Complex.I * ((n.val : ℂ) - (m.val : ℂ))

private theorem pair_entry {d : ℕ} (t : Fin d → ℝ) (j m n : Fin d) :
    star (fourier t j m) * fourier t j n =
      (d : ℂ)⁻¹ * Complex.exp (freqGap m n * (t j : ℂ)) := by
  have hs : (↑(Real.sqrt (d : ℝ)) : ℂ)⁻¹ * (↑(Real.sqrt (d : ℝ)) : ℂ)⁻¹ =
      (d : ℂ)⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  simp only [fourier, Matrix.of_apply, Complex.star_def, map_mul, map_inv₀,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_mul_mul_comm, hs, ← Complex.exp_add]
  refine congrArg (fun z : ℂ => (d : ℂ)⁻¹ * Complex.exp z) ?_
  simp only [freqGap, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private theorem gap_ne_one_of_lt {d : ℕ} [NeZero d] {m n : Fin d} (h : m < n) :
    Complex.exp (freqGap m n / (d : ℂ)) ≠ 1 := by
  have hmn : m.val < n.val := h
  intro he
  have hdiv : d ∣ n.val - m.val := by
    apply (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff
      (k := n.val - m.val) (N := d) (NeZero.ne d)).mp
    rw [Nat.cast_sub hmn.le]
    simpa only [freqGap, Complex.ofReal_mul, Complex.ofReal_ofNat] using he
  have hpos : 0 < n.val - m.val := by omega
  exact (not_lt.mpr (Nat.le_of_dvd hpos hdiv))
    (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt)

private theorem gap_ne_one {d : ℕ} [NeZero d] {m n : Fin d} (h : m ≠ n) :
    Complex.exp (freqGap m n / (d : ℂ)) ≠ 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact gap_ne_one_of_lt hlt
  · intro he
    apply gap_ne_one_of_lt hgt
    rw [show freqGap n m = -freqGap m n by unfold freqGap; ring,
      neg_div, Complex.exp_neg, he, inv_one]

private theorem gap_sum {d : ℕ} [NeZero d] {m n : Fin d} (h : m ≠ n) :
    (∑ j : Fin d, Complex.exp (freqGap m n / (d : ℂ)) ^ j.val) = 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hp : Complex.exp (freqGap m n / (d : ℂ)) ^ d = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (d : ℂ) * (freqGap m n / (d : ℂ)) =
        (n.val : ℂ) * (2 * Real.pi * Complex.I) -
        (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [freqGap, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hd] <;> ring
    rw [hmul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I,
      Complex.exp_nat_mul_two_pi_mul_I, div_one]
  have hg := geom_sum_mul (Complex.exp (freqGap m n / (d : ℂ))) d
  rw [hp, sub_self, Finset.sum_range (n := d)
    (fun j => Complex.exp (freqGap m n / (d : ℂ)) ^ j)] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (gap_ne_one h))

/-- A common translation of the nodes preserves the identity Gram matrix. -/
theorem gram_grid (d : ℕ) [NeZero d] (u : ℝ) :
    (fourier (grid d u))ᴴ * fourier (grid d u) = 1 := by
  apply Matrix.ext
  intro m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pair_entry]
  by_cases h : m = n
  · subst n
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [Matrix.one_apply_eq]
    simp [freqGap, nsmul_eq_mul, hd]
  · rw [Matrix.one_apply_ne h]
    have hsplit (j : Fin d) :
        Complex.exp (freqGap m n * (grid d u j : ℂ)) =
          Complex.exp (freqGap m n * (u : ℂ)) *
          Complex.exp (freqGap m n / (d : ℂ)) ^ j.val := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      apply congrArg Complex.exp
      simp only [grid, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, ← Finset.mul_sum, gap_sum h, mul_zero, mul_zero]

/-- Exact Gram energy preservation for every complex column vector. -/
theorem BD_dft_column_gram (d : ℕ) [NeZero d] (u : ℝ)
    (V : Matrix (Fin d) (Fin 1) ℂ) :
    (fourier (grid d u)*V)ᴴ * (fourier (grid d u)*V) = Vᴴ*V := by
  calc
    _ = Vᴴ*((fourier (grid d u))ᴴ*fourier (grid d u))*V := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [gram_grid,Matrix.mul_one]

#print axioms gram_grid
#print axioms BD_dft_column_gram

end BugeaudDurand.PrimeDFT
end
