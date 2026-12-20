import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Moments

/-!
# BX-02. Recovery on known finite support

The columns are weighted by positive real numbers. The Lagrange basis gives
an explicit left inverse on complex coefficients. The order of the nodes
only enters the unsquared Vandermonde determinant.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open scoped Matrix ComplexOrder

variable {d : ℕ} {w z : Fin d → ℝ} {c : Fin d → ℂ}

/-- Coefficient of degree `n` in the Lagrange polynomial for node `i`. -/
def lagrangeCoeff (z : Fin d → ℝ) (i n : Fin d) : ℂ :=
  (Lagrange.basis Finset.univ (fun j => (z j : ℂ)) i).coeff n.val

theorem lagrangeCoeff_eval (hz : Function.Injective z) (i j : Fin d) :
    (∑ n : Fin d, lagrangeCoeff z i n * (z j : ℂ) ^ n.val) =
      if i = j then 1 else 0 := by
  let v : Fin d → ℂ := fun k => (z k : ℂ)
  have hv : Function.Injective v := Complex.ofReal_injective.comp hz
  let L := Lagrange.basis Finset.univ v i
  have hd : L.natDegree < d := by
    unfold L
    rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.one_pos
  change (∑ n : Fin d, L.coeff n.val * v j ^ n.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun n => L.coeff n * v j ^ n),
    ← Polynomial.eval_eq_sum_range' hd]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact Lagrange.eval_basis_self hv.injOn (Finset.mem_univ i)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (v := v) h (Finset.mem_univ j)

/-- The unnormalized inverse works even for a vanishing weight. -/
theorem weighted_recover (hz : Function.Injective z) (w : Fin d → ℝ)
    (c : Fin d → ℂ) (i : Fin d) :
    (∑ n : Fin d, lagrangeCoeff z i n * moment w z c n.val) = c i * (w i : ℂ) := by
  unfold moment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin d, c j * (w j : ℂ) *
        (∑ n : Fin d, lagrangeCoeff z i n * (z j : ℂ) ^ n.val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    _ = c i * (w i : ℂ) := by
      simp_rw [lagrangeCoeff_eval hz i]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Formula (4). Exactly the entries at indices `0,…,d-1` are used. -/
theorem recover (hw : ∀ i, 0 < w i) (hz : Function.Injective z)
    (c : Fin d → ℂ) (i : Fin d) :
    c i = 1 / (w i : ℂ) * ∑ n : Fin d, lagrangeCoeff z i n * moment w z c n.val := by
  rw [weighted_recover hz]
  have hi : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  rw [mul_comm (c i), ← mul_assoc, div_mul_cancel₀ _ hi, one_mul]

theorem moment_injective (hw : ∀ i, 0 < w i) (hz : Function.Injective z) :
    Function.Injective (fun c : Fin d → ℂ => fun n : Fin d => moment w z c n.val) := by
  intro c h he
  funext i
  rw [recover hw hz c i, recover hw hz h i]
  exact congrArg (fun m : Fin d → ℂ =>
    1 / (w i : ℂ) * ∑ n : Fin d, lagrangeCoeff z i n * m n) he

theorem exists_moment_ne_zero (hw : ∀ i, 0 < w i) (hz : Function.Injective z)
    (hc : c ≠ 0) : ∃ n : Fin d, moment w z c n.val ≠ 0 := by
  by_contra hn
  apply hc
  apply moment_injective hw hz
  funext n
  have hm : moment w z c n.val = 0 := by
    by_contra h
    exact hn ⟨n, h⟩
  change moment w z c n.val = moment w z 0 n.val
  rw [hm]
  simp [moment]

/-- The finite initial part of the heat energy is already strictly positive. -/
theorem finite_energy_pos (hw : ∀ i, 0 < w i) (hz : Function.Injective z)
    (hc : c ≠ 0) :
    0 < ∑ n : Fin d, ‖moment w z c n.val‖ ^ 2 /
      ((n.val.factorial : ℝ) * (n.val + 1).factorial) := by
  obtain ⟨n, hn⟩ := exists_moment_ne_zero hw hz hc
  refine Finset.sum_pos' (fun k _ => div_nonneg (sq_nonneg _)
    (denom_pos k.val).le) ⟨n, Finset.mem_univ n, ?_⟩
  exact div_pos (pow_pos (norm_pos_iff.mpr hn) 2) (denom_pos n.val)

/-- Moment index down the rows, support index across the columns. -/
def momentMatrix (w z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (Matrix.vandermonde (fun i => (z i : ℂ)))ᵀ *
    Matrix.diagonal (fun i => (w i : ℂ))

def momentDiagonal (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun n : Fin d =>
    ((1 / ((n.val.factorial : ℝ) * (n.val + 1).factorial) : ℝ) : ℂ))

def finiteGram (w z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (momentMatrix w z)ᴴ * momentDiagonal d * momentMatrix w z

theorem momentMatrix_mulVec (w z : Fin d → ℝ) (c : Fin d → ℂ) (n : Fin d) :
    (momentMatrix w z *ᵥ c) n = moment w z c n.val := by
  rw [Matrix.mulVec_apply_eq_sum, moment]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentMatrix, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
  ring

theorem momentMatrix_injective (hw : ∀ i, 0 < w i) (hz : Function.Injective z) :
    Function.Injective (momentMatrix w z).mulVec := by
  intro c h he
  apply moment_injective hw hz
  funext n
  exact (momentMatrix_mulVec w z c n).symm.trans
    ((congrFun he n).trans (momentMatrix_mulVec w z h n))

/-- The matrix pairing uses the first argument `c` linearly. -/
theorem finiteGram_pair (w z : Fin d → ℝ) (c h : Fin d → ℂ) :
    star h ⬝ᵥ (finiteGram w z *ᵥ c) =
      ∑ n : Fin d, moment w z c n.val * star (moment w z h n.val) /
        (((n.val.factorial : ℝ) * (n.val + 1).factorial : ℝ) : ℂ) := by
  rw [finiteGram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Pi.star_apply, momentMatrix_mulVec, momentDiagonal, Matrix.mulVec_diagonal,
    momentMatrix_mulVec, Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem finiteGram_posDef (hw : ∀ i, 0 < w i) (hz : Function.Injective z) :
    (finiteGram w z).PosDef := by
  have hD : (momentDiagonal d).PosDef := by
    unfold momentDiagonal
    exact Matrix.PosDef.diagonal (d := fun n : Fin d => ((1 / denom n.val : ℝ) : ℂ))
      fun n => Complex.zero_lt_real.mpr (div_pos zero_lt_one (denom_pos n.val))
  exact hD.conjTranspose_mul_mul_same (B := momentMatrix w z) (momentMatrix_injective hw hz)

theorem det_momentMatrix (w z : Fin d → ℝ) :
    (momentMatrix w z).det =
      (((∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j - z i)) * ∏ i, w i : ℝ) : ℂ) := by
  rw [momentMatrix, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
    Matrix.det_diagonal]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub]

theorem det_momentDiagonal (d : ℕ) :
    (momentDiagonal d).det =
      ((1 / (∏ n : Fin d, (n.val.factorial : ℝ) * (n.val + 1).factorial) : ℝ) : ℂ) := by
  rw [momentDiagonal, Matrix.det_diagonal, ← Complex.ofReal_prod,
    Finset.prod_div_distrib, Finset.prod_const_one]

/-- Formula (5). The identity also holds for repeated nodes, zero weights
and the empty support. No nondegeneracy is needed to factor the determinant. -/
theorem det_finiteGram (w z : Fin d → ℝ) :
    (finiteGram w z).det =
      (((∏ i : Fin d, w i ^ 2) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j - z i) ^ 2) /
        (∏ n : Fin d, (n.val.factorial : ℝ) * (n.val + 1).factorial) : ℝ) : ℂ) := by
  rw [finiteGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    det_momentMatrix, det_momentDiagonal, Complex.star_def, Complex.conj_ofReal]
  simp only [Finset.prod_pow, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one]
  ring

#print axioms recover
#print axioms moment_injective
#print axioms exists_moment_ne_zero
#print axioms finite_energy_pos
#print axioms finiteGram_pair
#print axioms finiteGram_posDef
#print axioms det_finiteGram

end PrimeRadialHeatIsometry

end
