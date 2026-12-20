import New.Selmer.FitTwists
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# A factorization for the local determinant in DenominatorLe

The two test classes stay distinct. The finite-place bounds on their
cross minors are explicit hypotheses of the last theorem.
-/
set_option autoImplicit false

namespace RHRed.ProjectionContent

open Module Matrix Submodule

noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}

def pairing (a b : Fin d → V) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => inner ℂ (a i) (b j)

def frame {Z : Submodule ℂ V} (e : Module.Basis (Fin d) ℂ Z) : Fin d → V :=
  fun i => (e i : V)

/-- No matrix inversion is needed. The determinant of the Gram matrix
multiplies the tested projection determinant to give the two cross minors. -/
theorem cross {Z : Submodule ℂ V} [Z.HasOrthogonalProjection]
    (e : Module.Basis (Fin d) ℂ Z) (a b : Fin d → V) :
    (pairing a (fun j => Z.starProjection (b j))).det *
      (pairing (frame e) (frame e)).det =
    (pairing a (frame e)).det * (pairing (frame e) b).det := by
  let c : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => e.repr (Z.orthogonalProjectionOnto (b j)) i
  have expand (j : Fin d) : Z.starProjection (b j) =
      ∑ i, c i j • frame e i := by
    have H := congrArg Z.subtype (e.sum_repr (Z.orthogonalProjectionOnto (b j)))
    simp only [map_sum, map_smul] at H
    exact H.symm
  have factor (w : Fin d → V) :
      pairing w (fun j => Z.starProjection (b j)) = pairing w (frame e) * c := by
    apply Matrix.ext
    intro i j
    simp only [pairing, Matrix.of_apply, expand, inner_sum, inner_smul_right,
      Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have right : pairing (frame e) b = pairing (frame e) (frame e) * c := by
    rw [← factor (frame e)]
    apply Matrix.ext
    intro i j
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e i) (b j)).symm
  rw [factor a, right, det_mul, det_mul, mul_assoc, mul_comm c.det]

/-- All norms are taken *after* forming the complex determinant.
In particular ι need not commute with complex conjugation. -/
theorem local_iff {Z : Submodule ℂ V} [Z.HasOrthogonalProjection]
    {F : Type*} [NormedField F] (ι : ℂ ≃+* F)
    (e : Module.Basis (Fin d) ℂ Z)
    (a b : Fin d → V) (B : ℝ) :
    ‖ι (pairing a (fun j => Z.starProjection (b j))).det‖ ≤ B ↔
    ‖ι (pairing a (frame e)).det‖ * ‖ι (pairing (frame e) b).det‖ ≤
      B * ‖ι (pairing (frame e) (frame e)).det‖ := by
  have ht := congrArg (fun z : ℂ => ‖ι z‖) (cross e a b)
  simp only [map_mul, norm_mul] at ht
  rw [← ht]
  have hg : (pairing (frame e) (frame e)).det ≠ 0 := by
    change (Matrix.gram ℂ (fun i => e i)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr e.linearIndependent
  have hpos : 0 < ‖ι (pairing (frame e) (frame e)).det‖ := by
    apply norm_pos_iff.mpr
    exact fun h => hg (ι.injective (h.trans (map_zero ι).symm))
  exact (mul_le_mul_iff_left₀ hpos).symm

open Complex LevelPlaces.LevelForm

/-- A direct receiver at the compact source's type. The frame and the two
costs are fixed before the integral and tested families are quantified. -/
theorem denominator_of_cross {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n)
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) (β : ℝ)
    (h : ∀ d : ℕ, finrank ℂ Z = d →
      ∃ (e : Module.Basis (Fin d) ℂ Z) (L R : ℝ),
        0 ≤ L ∧
        (∀ a : Fin d → O.FormV, (∀ i (j : PadicPlace ℓ), a i ∈ integralForms j) →
          ‖ι (pairing a (frame e)).det‖ ≤ L) ∧
        (∀ b : Fin d → O.FormV, (∀ i, b i ∈ integralForms
          ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧ O.IsTested e₀ Zᗮ (b i)) →
          ‖ι (pairing (frame e) b).det‖ ≤ R) ∧
        L * R ≤ Real.exp (d * (Fintype.card r * β)) *
          ‖ι (pairing (frame e) (frame e)).det‖) :
    DenominatorLe ι O e₀ Z β := by
  intro d hd a b ha hb
  obtain ⟨e, L, R, hL, left, right, budget⟩ := h d hd
  apply (local_iff ι e a b _).mpr
  exact (mul_le_mul (left a ha) (right b hb) (norm_nonneg _) hL).trans budget

end
end RHRed.ProjectionContent

#check RHRed.ProjectionContent.denominator_of_cross
#print axioms RHRed.ProjectionContent.cross
#print axioms RHRed.ProjectionContent.local_iff
#print axioms RHRed.ProjectionContent.denominator_of_cross
