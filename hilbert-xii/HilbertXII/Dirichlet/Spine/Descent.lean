import HilbertXII.Dirichlet.Spine.Combine
import HilbertXII.Spine.SuppliedBasis
import HilbertXII.OneCX.Spine.Cofinal

/-! BX108. Descent, mixed trace comparison and the cofinal conclusion. -/
noncomputable section
namespace HilbertXII.Dirichlet

open Module HilbertXII.RayIdentification
open scoped IsMulCommutative

section
variable {K H : Type*} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsAbelianGalois K H]

theorem normal_adjoin (z : H) (hi : LinearIndependent K (fun g : H ≃ₐ[K] H => g z)) :
    IntermediateField.adjoin K ({z} : Set H) = ⊤ := by
  let A := IntermediateField.adjoin K ({z} : Set H)
  have hsub : A.fixingSubgroup ≤ (⊤ : IntermediateField K H).fixingSubgroup := by
    intro σ hσ
    have hz : σ z = z := (IntermediateField.mem_fixingSubgroup_iff A σ).mp hσ z
      (IntermediateField.mem_adjoin_simple_self K z)
    have he : σ = 1 := hi.injective (show σ z = (1 : H ≃ₐ[K] H) z from hz)
    rw [he]
    exact Subgroup.one_mem _
  have h : (⊤ : IntermediateField K H) ≤ IntermediateField.fixedField A.fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mpr hsub
  rw [IsGalois.fixedField_fixingSubgroup] at h
  exact top_unique h

theorem normal_descent (z : H) (hi : LinearIndependent K (fun g : H ≃ₐ[K] H => g z))
    (ht : Algebra.trace K H z = 1) (E : IntermediateField K H) [IsGalois K E] :
    IntermediateField.adjoin K ({algebraMap E H (Algebra.trace E H z)} : Set H) = E ∧
    Algebra.trace K E (Algebra.trace E H z) = 1 ∧
    ∃ c : Module.Basis (E ≃ₐ[K] E) K E, ∀ σ : E ≃ₐ[K] E, c σ = σ (Algebra.trace E H z) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hi
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K H))
  refine supplied_trace_descent z b ?_ ht E
  intro σ
  unfold b
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The reference element is arbitrary. No reference enters the coefficients. -/
theorem mixed_trace (ι : H →+* ℂ) (z a : H) (t : H ≃ₐ[K] H) :
    (∑ g : H ≃ₐ[K] H, ι (g a) * orbit K ι z (g * t)) =
      ι (algebraMap K H (Algebra.trace K H (a * t z))) := by
  rw [trace_eq_sum_automorphisms, map_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [map_mul g, map_mul ι] <;> rfl

end

section
variable {K Ω I : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem lift_generator (E : IntermediateField K Ω) (z : E)
    (hz : IntermediateField.adjoin K ({z} : Set E) = ⊤) :
    IntermediateField.adjoin K ({(z : Ω)} : Set Ω) = E := by
  have he : E.val '' ({z} : Set E) = ({(z : Ω)} : Set Ω) := by rw [Set.image_singleton] <;> rfl
  rw [← he, ← IntermediateField.adjoin_map, hz]
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, by trivial, rfl⟩

theorem normal_cofinal (E : I → IntermediateField K Ω) (z : ∀ i, E i)
    [hf : ∀ i, FiniteDimensional K (E i)] [ha : ∀ i, IsAbelianGalois K (E i)]
    (hcover : ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      IsAbelianGalois K L → ∃ i, L ≤ E i)
    (hn : ∀ i, LinearIndependent K (fun g : E i ≃ₐ[K] E i => g (z i))) :
    IntermediateField.adjoin K (Set.range (fun i => (z i : Ω))) = abelianCompositum K Ω := by
  exact adjoin_cofinal_generators E _ hf ha hcover
    (fun i => lift_generator (E i) (z i) (normal_adjoin (z i) (hn i)))

end
end HilbertXII.Dirichlet
end
