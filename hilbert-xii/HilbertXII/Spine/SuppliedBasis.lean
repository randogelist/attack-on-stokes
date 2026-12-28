import HilbertXII.Spine.Trace

/-! E02–E03. Interface for a supplied, explicit trace-one normal basis. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Module
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F] [IsGalois K F]

/-- A concrete normal generator can replace the default choice. -/
theorem supplied_trace_descent (a : F) (b : Module.Basis (F ≃ₐ[K] F) K F)
    (hb : ∀ σ : F ≃ₐ[K] F, b σ = σ a) (ha : Algebra.trace K F a = 1)
    (E : IntermediateField K F) [IsGalois K E] :
    IntermediateField.adjoin K ({algebraMap E F (Algebra.trace E F a)} : Set F) = E ∧
    Algebra.trace K E (Algebra.trace E F a) = 1 ∧
    ∃ c : Module.Basis (E ≃ₐ[K] E) K E, ∀ σ : E ≃ₐ[K] E, c σ = σ (Algebra.trace E F a) := by
  classical
  have hbase : b 1 = a := by rw [hb, AlgEquiv.one_apply]
  have hone : b.coord 1 a ≠ 0 := by
    rw [← hbase, Basis.coord_apply, Basis.repr_self_apply, if_pos rfl]
    exact one_ne_zero
  have hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → b.coord 1 (σ a) = 0 := by
    intro σ hσ
    rw [← hb σ, Basis.coord_apply, Basis.repr_self_apply, if_neg hσ]
  refine ⟨trace_adjoin_of_coord E a _ hone hoff, by rw [Algebra.trace_trace, ha], ?_⟩
  have hi := trace_independent_of_coord E a _ hone hoff
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K E)), ?_⟩
  intro σ
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end HilbertXII.RayIdentification
end
