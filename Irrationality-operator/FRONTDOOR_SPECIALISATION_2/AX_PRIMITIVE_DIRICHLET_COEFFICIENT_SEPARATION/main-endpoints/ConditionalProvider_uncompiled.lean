import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_01.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_02.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_03.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_04.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_05.SubAxiom_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Conditional injectivity subspine: weight, readout, primitive modulus,
then dependent index recovery. All premises are ordinary theorem arguments. -/
theorem ax02_injective_of_subaxioms
    (h02 : AX02_SUB02_WEIGHT_SEPARATION)
    (h03 : AX02_SUB03_CHARACTER_READOUT)
    (h04 : AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY)
    (h05 : AX02_SUB05_INDEX_RECOVERY) :
    Function.Injective dirichletCoefficient := by
  intro i j h
  have hw : i.weight = j.weight := h02 i j h
  have hr : AX02_PositiveCharacterReadout i j := h03 i j h hw
  have hm : i.primitive.modulus = j.primitive.modulus := h04 i j hr
  exact h05 i j hw hm hr

/-- AX02's frozen endpoint assembled from the five local sub-obligations.
This is a conditional theorem, not an unconditional native provider. -/
theorem ax02_of_subaxioms
    (h01 : AX02_SUB01_COEFFICIENT_LAWS)
    (h02 : AX02_SUB02_WEIGHT_SEPARATION)
    (h03 : AX02_SUB03_CHARACTER_READOUT)
    (h04 : AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY)
    (h05 : AX02_SUB05_INDEX_RECOVERY) :
    AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION :=
  ⟨h01.zero, h01.one, h01.mul, ax02_injective_of_subaxioms h02 h03 h04 h05⟩

end NumberTheory.FrontdoorSpecialisation2
