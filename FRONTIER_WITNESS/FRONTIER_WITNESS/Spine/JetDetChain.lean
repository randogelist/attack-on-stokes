import FRONTIER_WITNESS.Spine.JetDetComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Discard the first column and differentiate. For each of the remaining blocks,
the derivative only mixes a column with its immediate predecessor. The first
block loses one order each time, so that each differentiation leaves a smaller
copy of the same family, up to a common nonnegative exponential shift. -/

noncomputable section
namespace FrontierWitness.Jet

open Matrix

def rate (a j : ℕ) : ℕ := 2 * ((a+j)/4 - a/4)
def degree (a j : ℕ) : ℕ := min j ((a+j)%4)
def basis (a j : ℕ) (t : ℝ) : ℝ := t ^ degree a j * Real.exp ((rate a j : ℝ) * t)

def evaluation {n : ℕ} (a : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => basis a j.val (x i)

theorem basis_zero (a : ℕ) (t : ℝ) : basis a 0 t = 1 := by
  simp [basis, degree, rate]

def slopeColumn (a j : ℕ) (t : ℝ) : ℝ :=
  ((degree a (j+1) : ℝ) * t ^ (degree a (j+1) - 1)) * Real.exp ((rate a (j+1) : ℝ)*t)
    + t ^ degree a (j+1) * (Real.exp ((rate a (j+1) : ℝ)*t) * (rate a (j+1) : ℝ))

theorem basis_diff (a j : ℕ) (t : ℝ) :
    HasDerivAt (basis a (j+1)) (slopeColumn a j t) t := by
  have hp := hasDerivAt_pow (degree a (j+1)) t
  have he := (hasDerivAt_const_mul (x := t) (rate a (j+1) : ℝ)).exp
  simpa only [basis, slopeColumn, Pi.mul_def] using! hp.mul he

def pivot (a j : ℕ) : ℕ :=
  if rate a (j+1) = 0 then j+1 else rate a (j+1)

private def side (a j : ℕ) : ℕ :=
  if rate a (j+1) = 0 then 0 else degree a (j+1)

private def shifted (a j : ℕ) (t : ℝ) : ℝ :=
  t ^ degree (a+1) j * Real.exp ((rate a (j+1) : ℝ)*t)

theorem pivot_pos (a j : ℕ) : 0 < pivot a j := by
  unfold pivot
  split <;> omega

private theorem side_zero (a : ℕ) : side a 0 = 0 := by
  unfold side degree rate
  split <;> omega

private theorem shifted_eq (a j : ℕ) (t : ℝ) :
    shifted a j t = Real.exp ((rate a 1 : ℝ) * t) * basis (a+1) j t := by
  have hr : rate a (j+1) = rate a 1 + rate (a+1) j := by unfold rate; omega
  unfold shifted basis
  rw [hr, Nat.cast_add, add_mul, Real.exp_add]
  ring

private theorem slope_eq (a j : ℕ) (t : ℝ) :
    slopeColumn a j t = (pivot a j : ℝ) * shifted a j t +
      (side a j : ℝ) * shifted a (j-1) t := by
  by_cases hz : rate a (j+1) = 0
  · have hd : degree a (j+1) = j+1 := by unfold rate at hz; unfold degree; omega
    have hd' : degree (a+1) j = j := by unfold rate at hz; unfold degree; omega
    simp [slopeColumn, shifted, pivot, side, hz, hd, hd'] <;> ring
  · have hd : degree (a+1) j = degree a (j+1) := by
      unfold rate at hz; unfold degree; omega
    by_cases hm : degree a (j+1) = 0
    · simp [slopeColumn, shifted, pivot, side, hz, hd, hm] <;> ring
    · have hp : degree (a+1) (j-1) = degree a (j+1) - 1 := by
        unfold rate at hz; unfold degree at hm ⊢; omega
      have hr : rate a (j-1+1) = rate a (j+1) := by
        unfold degree at hm; unfold rate at hz ⊢; omega
      simp only [slopeColumn, pivot, side, if_neg hz, shifted, hd, hp, hr]
      ring

private def slopeMatrix {n : ℕ} (a : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => slopeColumn a j.val (x i)

private def scaledMatrix {n : ℕ} (a : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (pivot a j.val : ℝ) * shifted a j.val (x i)

private theorem slope_triangular {n : ℕ} (a : ℕ) (x : Fin n → ℝ) :
    (slopeMatrix a x).det = (scaledMatrix a x).det := by
  cases n with
  | zero => rw [Matrix.det_fin_zero, Matrix.det_fin_zero]
  | succ n =>
    symm
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred
      (fun j => -(side a (j.val+1) : ℝ) / (pivot a j.val : ℝ)) ?_ ?_
    · intro i
      simp [slopeMatrix, scaledMatrix, slope_eq, side_zero]
    · intro i j
      have hp : (pivot a j.val : ℝ) ≠ 0 := by
        exact_mod_cast (pivot_pos a j.val).ne'
      simp only [scaledMatrix, slopeMatrix, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
        slope_eq, Nat.add_sub_cancel]
      field_simp
      <;> ring

def pivotProd (a n : ℕ) : ℕ := ∏ j : Fin n, pivot a j.val

theorem slope_det {n : ℕ} (a : ℕ) (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => slopeColumn a j.val (x i)).det =
      (pivotProd a n : ℝ) *
        ((∏ i : Fin n, Real.exp ((rate a 1 : ℝ)*x i)) * (evaluation (a+1) x).det) := by
  change (slopeMatrix a x).det = _
  rw [slope_triangular]
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => Real.exp ((rate a 1 : ℝ)*x i) * evaluation (a+1) x i j
  have hb : scaledMatrix a x = Matrix.of (fun i j => (pivot a j.val : ℝ) * B i j) := by
    ext i j
    simp only [scaledMatrix, Matrix.of_apply, B, evaluation, shifted_eq]
  rw [hb, Matrix.det_mul_row (fun j : Fin n => (pivot a j.val : ℝ)) B]
  have hB : B.det = (∏ i : Fin n, Real.exp ((rate a 1 : ℝ)*x i)) *
      (evaluation (a+1) x).det :=
    Matrix.det_mul_column (fun i : Fin n => Real.exp ((rate a 1 : ℝ)*x i))
      (evaluation (a+1) x)
  rw [hB, pivotProd, Nat.cast_prod]

end FrontierWitness.Jet
end
