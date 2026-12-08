import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.SUB_PACKAGE_MAIN

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Exact independent work-check of the public AX02 conditional interface. -/
theorem ax02_subspine_workcheck
    (h01 : AX02_SUB01_COEFFICIENT_LAWS)
    (h02 : AX02_SUB02_WEIGHT_SEPARATION)
    (h03 : AX02_SUB03_CHARACTER_READOUT)
    (h04 : AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY)
    (h05 : AX02_SUB05_INDEX_RECOVERY) :
    AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION :=
  ax02_of_subaxioms h01 h02 h03 h04 h05

end NumberTheory.FrontdoorSpecialisation2
