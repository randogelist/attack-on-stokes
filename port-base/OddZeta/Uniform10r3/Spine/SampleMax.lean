import OddZeta.Uniform10r3.Spine.Bilinear

/-! Compactness gives a sample with maximal absolute determinant.
Replacing one column then bounds the corresponding Cramer coordinate. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix

theorem exists_max_columns {k : ℕ} {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (x : Ω → Fin k → ℂ) (hx : Continuous x)
    (h : ∃ u, (columns x u).det ≠ 0) :
    ∃ u, (columns x u).det ≠ 0 ∧ ∀ i w, ‖((columns x u)⁻¹ i) ⬝ᵥ x w‖ ≤ 1 := by
  have hc : Continuous (columns x) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun u : Fin k → Ω => x (u j) i)
    exact (continuous_apply i).comp (hx.comp (continuous_apply j))
  have hd : Continuous (fun u => ‖(columns x u).det‖) := hc.matrix_det.norm
  obtain ⟨v, hv⟩ := h
  obtain ⟨u, _, hu⟩ :=
    isCompact_univ.exists_isMaxOn ⟨v, Set.mem_univ _⟩ hd.continuousOn
  have hm : ∀ z, ‖(columns x z).det‖ ≤ ‖(columns x u).det‖ :=
    isMaxOn_univ_iff.mp hu
  have hp : 0 < ‖(columns x u).det‖ := lt_of_lt_of_le (norm_pos_iff.mpr hv) (hm v)
  have hn : (columns x u).det ≠ 0 := norm_pos_iff.mp hp
  refine ⟨u, hn, ?_⟩
  intro i w
  have hup : (columns x u).updateCol i (x w) = columns x (Function.update u i w) := by
    apply Matrix.ext
    intro a b
    by_cases hbi : b = i
    · subst b
      rw [Matrix.updateCol_self]
      simp only [columns, Matrix.of_apply, Function.update_self]
    · rw [Matrix.updateCol_ne hbi]
      simp only [columns, Matrix.of_apply, Function.update_of_ne hbi]
  have hcr : (columns x u).det * (((columns x u)⁻¹ i) ⬝ᵥ x w) =
      (columns x (Function.update u i w)).det := by
    have hc' := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (columns x u) (x w)
      (isUnit_iff_ne_zero.mpr hn)) i
    rw [Matrix.cramer_apply, hup] at hc'
    exact hc'
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← norm_mul, hcr, mul_one]
  exact hm (Function.update u i w)

end UniformOddZeta.Sampling
