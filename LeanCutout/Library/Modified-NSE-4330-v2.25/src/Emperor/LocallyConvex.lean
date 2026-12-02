import Emperor.Frechet
import Emperor.Completeness
import SingularClosure.SobolevTrajectoryCalculus
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! Real locally convex vector space structures for the independently defined
physical and arithmetic all-orders Sobolev topologies. -/

set_option autoImplicit false

open SingularClosure TopologicalSpace

namespace Emperor

noncomputable section

/-- Fourier integration, measured at each actual Sobolev level, is real linear. -/
def spatialLevelsLinear : smoothFieldSubmodule →ₗ[ℝ] SobolevTower where
  toFun a := spatialLevels a
  map_add' a b := by
    funext s
    apply Subtype.ext
    exact datumFourierCoeff_add a.val b.val
      (show SmoothSigmaZero a.val from a.property).smooth.continuous
      (show SmoothSigmaZero b.val from b.property).smooth.continuous
  map_smul' r a := by
    funext s
    apply Subtype.ext
    exact datumFourierCoeff_real_smul r a.val

/-- The coefficient-defined arithmetic Sobolev levels use ordinary pointwise
addition and real scalar multiplication. -/
def arithmeticLevelsLinear : arithmeticSubmodule →ₗ[ℝ] SobolevTower where
  toFun b := arithmeticLevels b
  map_add' a b := by
    funext s
    apply Subtype.ext
    rfl
  map_smul' r a := by
    funext s
    apply Subtype.ext
    rfl

instance physical_topologicalAddGroup : IsTopologicalAddGroup ↥smoothFieldSubmodule :=
  topologicalAddGroup_induced spatialLevelsLinear

instance arithmetic_topologicalAddGroup : IsTopologicalAddGroup ↥arithmeticSubmodule :=
  topologicalAddGroup_induced arithmeticLevelsLinear

instance physical_continuousSMul : ContinuousSMul ℝ ↥smoothFieldSubmodule :=
  continuousSMul_induced spatialLevelsLinear

instance arithmetic_continuousSMul : ContinuousSMul ℝ ↥arithmeticSubmodule :=
  continuousSMul_induced arithmeticLevelsLinear

instance physical_locallyConvex : LocallyConvexSpace ℝ ↥smoothFieldSubmodule :=
  LocallyConvexSpace.induced spatialLevelsLinear

instance arithmetic_locallyConvex : LocallyConvexSpace ℝ ↥arithmeticSubmodule :=
  LocallyConvexSpace.induced arithmeticLevelsLinear

/-- The induced seminorm topologies and usual pointwise real vector space operations
make both constrained carriers completely metrizable locally convex vector spaces. -/
theorem both_spaces_frechet :
    (IsTopologicalAddGroup ↥smoothFieldSubmodule ∧ ContinuousSMul ℝ ↥smoothFieldSubmodule ∧
      LocallyConvexSpace ℝ ↥smoothFieldSubmodule ∧ IsCompletelyMetrizableSpace ↥smoothFieldSubmodule) ∧
    (IsTopologicalAddGroup ↥arithmeticSubmodule ∧ ContinuousSMul ℝ ↥arithmeticSubmodule ∧
      LocallyConvexSpace ℝ ↥arithmeticSubmodule ∧ IsCompletelyMetrizableSpace ↥arithmeticSubmodule) :=
  ⟨⟨physical_topologicalAddGroup, physical_continuousSMul, physical_locallyConvex,
      smoothField_completelyMetrizable⟩,
    ⟨arithmetic_topologicalAddGroup, arithmetic_continuousSMul, arithmetic_locallyConvex,
      arithmeticField_completelyMetrizable⟩⟩

end

end Emperor
