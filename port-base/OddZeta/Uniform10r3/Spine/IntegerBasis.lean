import OddZeta.Uniform10r3.Spine.MatrixProduct
import OddZeta.Uniform10r3.Spine.LocalMinor

/-! A common valuation bound on the nonzero maximal minors survives
integer linear combinations of rows or columns. -/
noncomputable section
namespace UniformOddZeta
open Matrix

theorem integer_basis_left {k p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (A : Matrix (Fin k) ι ℤ) (B : Matrix ι (Fin k) ℚ) (w : ℤ)
    (h : ∀ f : Fin k → ι, Function.Injective f → (B.submatrix f id).det ≠ 0 →
      w ≤ padicValRat p (B.submatrix f id).det)
    (hne : (A.map (fun x => (x : ℚ)) * B).det ≠ 0) :
    w ≤ padicValRat p (A.map (fun x => (x : ℚ)) * B).det := by
  classical
  let term (f : Fin k → ι) : ℚ :=
    (∏ i, (A i (f i) : ℚ)) * (B.submatrix f id).det
  have he : (A.map (fun x => (x : ℚ)) * B).det = ∑ f, term f :=
    determinant_product_sum (A.map (fun x => (x : ℚ))) B
  rw [he] at hne ⊢
  refine val_sum_ge Finset.univ term w ?_ hne
  intro f _ hf
  unfold term at hf ⊢
  have ha : (∏ i, (A i (f i) : ℚ)) ≠ 0 := fun hz => hf (by rw [hz, zero_mul])
  have hb : (B.submatrix f id).det ≠ 0 := fun hz => hf (by rw [hz, mul_zero])
  have hu : 0 ≤ padicValRat p (∏ i, (A i (f i) : ℚ)) := by
    rw [val_prod_eq (p := p) Finset.univ (fun i => (A i (f i) : ℚ)) ha]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [padicValRat.of_int]
    exact Int.ofNat_nonneg _
  rw [padicValRat.mul ha hb]
  exact (h f (injective_subrows B f hb) hb).trans (le_add_of_nonneg_left hu)

theorem integer_basis_right {k p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin k) ℤ) (B : Matrix (Fin k) ι ℚ) (w : ℤ)
    (h : ∀ f : Fin k → ι, Function.Injective f → (B.submatrix id f).det ≠ 0 →
      w ≤ padicValRat p (B.submatrix id f).det)
    (hne : (B * A.map (fun x => (x : ℚ))).det ≠ 0) :
    w ≤ padicValRat p (B * A.map (fun x => (x : ℚ))).det := by
  have he : ((Aᵀ).map (fun x => (x : ℚ)) * Bᵀ).det =
      (B * A.map (fun x => (x : ℚ))).det := by
    change ((A.map (fun x => (x : ℚ)))ᵀ * Bᵀ).det = _
    rw [← Matrix.transpose_mul, Matrix.det_transpose]
  rw [← he] at hne ⊢
  refine integer_basis_left (p := p) Aᵀ Bᵀ w ?_ hne
  intro f hf
  have hs : ((Bᵀ).submatrix f id).det = (B.submatrix id f).det := by
    change ((B.submatrix id f)ᵀ).det = _
    rw [Matrix.det_transpose]
  rw [hs]
  exact h f hf

end UniformOddZeta
