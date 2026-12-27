import FRONTIER10C.CFGeneration

/-! Coordinatewise changes that preserve membership in every intermediate field. -/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Every subfamily generates the same field before and after the change. -/
theorem cf_adjoin_eq {ι : Type} {x y : ι → ℝ}
    (h : ∀ (i : ι) (E : IntermediateField ℚ ℝ), y i ∈ E ↔ x i ∈ E)
    (s : Set ι) :
    IntermediateField.adjoin ℚ (y '' s) = IntermediateField.adjoin ℚ (x '' s) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (h i _).mpr (IntermediateField.subset_adjoin ℚ (x '' s) ⟨i, hi, rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (h i _).mp (IntermediateField.subset_adjoin ℚ (y '' s) ⟨i, hi, rfl⟩)

/-- The same membership test works inside the relative algebraic closure. -/
private theorem cf_transport_over {x y : ℝ}
    (h : ∀ E : IntermediateField ℚ ℝ, y ∈ E ↔ x ∈ E)
    (E : IntermediateField ℚ ℝ) (hx : Transcendental (↥E) x) :
    Transcendental (↥E) y := by
  intro hy
  let C := algebraicClosure (↥E) ℝ
  have hyC : y ∈ C := mem_algebraicClosure_iff.mpr hy
  have hxC : x ∈ C := (h (C.restrictScalars ℚ)).mp hyC
  exact hx (mem_algebraicClosure_iff.mp hxC)

/-- Reversible rational changes can differ in every coordinate. -/
theorem cf_transport {ι : Type} {x y : ι → ℝ}
    (hx : AlgebraicIndependent ℚ x)
    (h : ∀ (i : ι) (E : IntermediateField ℚ ℝ), y i ∈ E ↔ x i ∈ E) :
    AlgebraicIndependent ℚ y := by
  refine algebraicIndependent_of_finite_type' (algebraMap ℚ ℝ).injective ?_
  intro s _ _ i hi
  apply (IntermediateField.transcendental_adjoin_iff
    (F := ℚ) (s := y '' s) (x := y i)).mp
  rw [cf_adjoin_eq h s]
  apply cf_transport_over (h i)
  exact (IntermediateField.transcendental_adjoin_iff
    (F := ℚ) (s := x '' s) (x := x i)).mpr (hx.transcendental_adjoin hi)

end
end FRONTIER10C.DTA
