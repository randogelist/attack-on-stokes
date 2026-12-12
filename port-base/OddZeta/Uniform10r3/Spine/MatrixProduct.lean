import Mathlib

/-! Expand a rectangular matrix product by multilinearity in its rows.
A nonzero summand must use distinct rows of the second factor. -/
namespace UniformOddZeta

theorem determinant_product_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin k) ι ℚ) (B : Matrix ι (Fin k) ℚ) :
    (A * B).det = ∑ f : Fin k → ι, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  let D := (Matrix.detRowAlternating (n := Fin k) (R := ℚ)).toMultilinearMap
  let g : Fin k → ι → Fin k → ℚ := fun i a j => A i a * B a j
  have hm : (A * B).det = D (fun i => ∑ a, g i a) := by
    change D (A * B : Matrix (Fin k) (Fin k) ℚ) = _
    apply congrArg D
    funext i j
    simp only [Matrix.mul_apply, Finset.sum_apply, g]
  rw [hm, MultilinearMap.map_sum (α := fun _ => ι) D g]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Matrix.det_mul_column (fun i => A i (f i)) (B.submatrix f id)

theorem injective_subrows {k : ℕ} {ι : Type*} (B : Matrix ι (Fin k) ℚ)
    (f : Fin k → ι) (h : (B.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra hne
  apply h
  apply Matrix.det_zero_of_row_eq hne
  funext b
  change B (f i) b = B (f j) b
  rw [hij]

end UniformOddZeta
