import EmporerAllDimensions.HerglotzDynamics.Spine.Obstruction
import EmporerAllDimensions.HerglotzDynamics.Spine.Shift

/-! Purely topological representation and its local compactness obstruction.
The universal time step and the compact family do not depend on X or T. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Topology
open scoped Topology

theorem model_compact : IsCompact (Set.range cubeMap) :=
  isCompact_range cubeMap.continuous

theorem EMPORER_HERGLOTZ_DYNAMICS (X : Type*) [TopologicalSpace X] [T3Space X]
    [TopologicalSpace.SecondCountableTopology X] :
    IsCompact (Set.range cubeMap) ∧ (∀ A : Model, IsProfile A.val) ∧
    Continuous shift ∧
    ∀ T : X → X, Continuous T →
      ∃ e : X → Model, IsEmbedding e ∧
        ∀ (n : ℕ) (x : X), shift^[n] (e x) = e (T^[n] x) :=
  ⟨model_compact, model_strict, shift_continuous, fun T hT => shift_universal T hT⟩

/-- An embedded infinite-dimensional vector space cannot be locally closed
inside this compact model. Its continuous inverse is a map on its image. -/
theorem range_not_locally_closed {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [TopologicalSpace F] [LocallyCompactSpace F] (hE : ¬ FiniteDimensional ℝ E)
    {f : E → F} (hf : IsEmbedding f) : ¬ IsLocallyClosed (Set.range f) := by
  intro h
  letI : LocallyCompactSpace E := hf.isInducing.locallyCompactSpace h
  exact hE (FiniteDimensional.of_locallyCompactSpace ℝ)

theorem no_model_decoder {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (hE : ¬ FiniteDimensional ℝ E) {f : E → Model} {g : Model → E}
    (hf : Continuous f) (hg : Continuous g) {x : E} {U : Set E} (hu : U ∈ 𝓝 x) :
    ¬ ∀ y ∈ U, g (f y) = y := by
  letI : CompactSpace Model := isCompact_iff_compactSpace.mp model_compact
  exact no_continuous_recovery hE hf hg hu

#print axioms EMPORER_HERGLOTZ_DYNAMICS
#print axioms no_model_decoder
#print axioms range_not_locally_closed
#print axioms matrix_embedding
#print axioms range_family
#print axioms transform_strict
#print axioms transform_boundary
#print axioms transform_injective
#print axioms not_injOn_open

end EmporerAllDimensions.HerglotzDynamics
end
