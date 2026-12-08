import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubaxiomDischarge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_04.OuterAbsoluteSummability_uncompiled

/-! AX04 public endpoint: assemble the conditional subspine with its
three theorem-backed discharge candidates. Preserve the previous outer
summability lemmas as public imports. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Unconditional AX04 proof candidate. All local sub-axioms are supplied
by their exact discharge theorems; no research premise is an argument. -/
theorem ax04_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY :=
  ax04_of_subaxioms
    ax04_cubicMajorant_native
    ax04_innerComparison_native
    ax04_digitNorm_native

end NumberTheory.FrontdoorSpecialisation2
