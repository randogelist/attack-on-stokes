import Emperor.Classification
import Emperor.Completeness
import Emperor.Frechet
import Emperor.JetEquiv
import Emperor.LocallyConvex
import Emperor.EuclideanMoments
import Emperor.Series

/-! The arithmetic Fourier representation of smooth solenoidal data on the unit three-torus. -/
namespace Emperor

open Filter MeasureTheory SingularClosure TopologicalSpace
open scoped BigOperators Topology

universe u

noncomputable section

/-- The isomorphism is characterized by the actual cube integral and by convergence of the
arithmetic Fourier series to the inverse field. Its range is specified on arbitrary raw
coefficient families, including uniqueness of the physical representative. -/
theorem ANALYTICAL_EMPORER_IDENTITY :
    (∃ T : smoothFieldSubmodule ≃L[ℝ] arithmeticSubmodule,
      (∀ (u : smoothFieldSubmodule) (g : PrimeIndex) (i : Fin 3),
        (T u).val g i = ∫ x in unitCube, star (fourierCharacter (valuation g) x) * (u.val x i : ℂ)) ∧
      (∀ (b : arithmeticSubmodule) (x : Vec) (i : Fin 3),
        HasSum (fun g : PrimeIndex => b.val g i * fourierCharacter (valuation g) x)
          (((T.symm b).val x i : ℝ) : ℂ))) ∧
    (∀ b : ArithmeticCoeff, Admissible b ↔ ∃! a : SmoothField,
      ∀ g : PrimeIndex, ∀ i : Fin 3, datumFourierCoeff a.val (valuation g) i = b g i) ∧
    physicalJetTopology = smoothFieldTopologicalSpace ∧
    (∀ (ι : Type u) (l : Filter ι) (f : ι → ArithmeticField) (b : ArithmeticField),
      Tendsto f l (𝓝 b) ↔ EuclideanMomentConverges l f b) ∧
    (IsTopologicalAddGroup ↥smoothFieldSubmodule ∧ ContinuousSMul ℝ ↥smoothFieldSubmodule ∧
      LocallyConvexSpace ℝ ↥smoothFieldSubmodule ∧ IsCompletelyMetrizableSpace ↥smoothFieldSubmodule) ∧
    (IsTopologicalAddGroup ↥arithmeticSubmodule ∧ ContinuousSMul ℝ ↥arithmeticSubmodule ∧
      LocallyConvexSpace ℝ ↥arithmeticSubmodule ∧ IsCompletelyMetrizableSpace ↥arithmeticSubmodule) := by
  refine ⟨⟨arithmeticFourierFrechetEquiv, ?_, ?_⟩, admissible_iff_existsUnique,
    physicalJetTopology_eq_spatialTopology, (fun _ l f b => arithmetic_tendsto_iff_euclideanMoments l f b),
    both_spaces_frechet⟩
  · intro u g i
    exact arithmeticFourierFrechetEquiv_apply u g i
  · intro b x i
    have hb : ArithmeticRapid b.val ∧ ArithmeticReality b.val ∧
        ArithmeticMeanZero b.val ∧ ArithmeticSolenoidal b.val := b.property
    exact arithmeticHarmonics_hasSum b.val hb.1 hb.2.1 i x

end
end Emperor
