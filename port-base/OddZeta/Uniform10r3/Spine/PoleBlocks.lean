import OddZeta.Uniform10r3.Spine.ClassProduct
import OddZeta.Uniform10r3.Spine.PascalShift
import OddZeta.Uniform10r3.Spine.InnerCleared

/-! A residue partition is arbitrary in this identity. The integral basis
change is independent of the moment functional and the two picks. -/
noncomputable section
namespace UniformOddZeta
open Matrix

def translateRat (n : ℕ) (b : ℤ) := (translateBasis n b).map (fun x => (x:ℚ))

theorem translate_rat_inverse (n : ℕ) (b : ℤ) :
    translateRat n b * translateRat n (-b) = 1 := by
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ =>
    (Int.castRingHom ℚ).mapMatrix A) (translate_inverse n b)
  rw [map_mul, map_one] at hh
  exact hh

def shiftedBlock {n : ℕ} (b : ℤ) (A : Matrix (Fin n) (Fin n) ℚ) :=
  translateRat n (-b) * A * (translateRat n (-b))ᵀ

theorem undo_shift {n : ℕ} (b : ℤ) (A : Matrix (Fin n) (Fin n) ℚ) :
    translateRat n b * shiftedBlock b A * (translateRat n b)ᵀ = A := by
  unfold shiftedBlock
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, translate_rat_inverse, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.transpose_mul, translate_rat_inverse,
    Matrix.transpose_one, Matrix.mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def poleSlice (r t Q : ℕ) (z : ℕ → ℤ) (tag : ℕ → ι) (c : ι) :
    Matrix (Fin (halfDegree r t + 1)) (Fin (halfDegree r t + 1)) ℚ :=
  Matrix.of fun i j =>
    ∑ s ∈ Finset.Icc r (cutoff r - 1), ∑ p ∈ innerField t,
      if tag p = c then
        innerDerived r t (innerCoeff r t (i.val+j.val)) s p *
          ((z s:ℚ) - Q * harmonic s p)
      else 0

theorem pole_slice_sum (r t Q : ℕ) (z : ℕ → ℤ) (tag : ℕ → ι) (I J : Pick r t) :
    poleMatrix r t Q z I J = ∑ c, (poleSlice r t Q z tag c).submatrix I J := by
  ext i j
  simp only [poleMatrix, poleMoment, Matrix.sum_apply, Matrix.submatrix_apply,
    poleSlice, Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- It suffices to prove entry valuations after changing both monomial bases
to powers of Y − b(c). There is no requirement that I and J coincide. -/
theorem pole_block_form {p : ℕ} (r t Q : ℕ) (z : ℕ → ℤ) (tag : ℕ → ι)
    (b w : ι → ℤ) (I J : Pick r t)
    (h : ∀ c i j, shiftedBlock (b c) (poleSlice r t Q z tag c) i j ≠ 0 →
      w c + 1 + (i.val:ℤ) + (j.val:ℤ) ≤
        padicValRat p (shiftedBlock (b c) (poleSlice r t Q z tag c) i j)) :
    BlockForm p w (poleMatrix r t Q z I J) := by
  let n := halfDegree r t + 1
  refine class_product w _ n (fun c => (translateBasis n (b c)).submatrix I id)
    (fun c => (translateBasis n (b c)).submatrix J id)
    (fun c => shiftedBlock (b c) (poleSlice r t Q z tag c)) ?_ h
  rw [pole_slice_sum r t Q z tag I J]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A.submatrix I J)
    (undo_shift (b c) (poleSlice r t Q z tag c)).symm

#print axioms UniformOddZeta.pole_block_form
end UniformOddZeta
