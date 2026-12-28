import Mathlib

/-! Equation (142). Work in a common ambient field such as ℂ. -/

namespace HilbertXII.RayIdentification

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {I : Type*}

/-- The compositum of the finite abelian subextensions in the given ambient field. -/
noncomputable def abelianCompositum (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :
    IntermediateField K Ω :=
  sSup {E : IntermediateField K Ω | FiniteDimensional K E ∧ IsAbelianGalois K E}

/-- The field-theoretic cofinality input is explicit. No class field theory
or equality for raw analytic samples is inferred from this lemma. -/
theorem adjoin_cofinal_generators (E : I → IntermediateField K Ω) (a : I → Ω)
    (hfinite : ∀ i, FiniteDimensional K (E i))
    (habelian : ∀ i, IsAbelianGalois K (E i))
    (hcover : ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      IsAbelianGalois K L → ∃ i, L ≤ E i)
    (hgen : ∀ i, IntermediateField.adjoin K ({a i} : Set Ω) = E i) :
    IntermediateField.adjoin K (Set.range a) = abelianCompositum K Ω := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    apply IntermediateField.adjoin_simple_le_iff.mp
    rw [hgen]
    unfold abelianCompositum
    apply le_sSup
    exact ⟨hfinite i, habelian i⟩
  · unfold abelianCompositum
    apply sSup_le
    intro L hL
    obtain ⟨i, hi⟩ := hcover L hL.1 hL.2
    refine hi.trans ?_
    rw [← hgen i]
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin K (Set.range a) ⟨i, rfl⟩)

end HilbertXII.RayIdentification
