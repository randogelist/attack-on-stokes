import FRONTIER_PRIME.DegreeFactorization.RootFields
import FRONTIER_PRIME.DiscriminantBound.Hadamard

/-!
# Bounding a rational basis discriminant by its complex embeddings

Index the embeddings by the basis and apply the determinant bound to
the resulting square matrix.
-/

namespace FrontierPrime.DB
set_option autoImplicit false

theorem embedding_bound {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ (i) (σ : K →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ 2) :
    |(Algebra.discr ℚ b : ℝ)| ≤
      ((4 : ℝ) * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis b])
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have hM (i j : ι) : ‖M i j‖ ≤ 2 := by
    simpa [M, Algebra.embeddingsMatrixReindex] using hb i (e j)
  have hd : algebraMap ℚ ℂ (Algebra.discr ℚ b) = M.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  calc
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
      rw [eq_ratCast, Complex.norm_ratCast]
    _ = ‖M.det‖ ^ 2 := by rw [hd, norm_pow]
    _ ≤ _ := det_bound M hM

end FrontierPrime.DB
