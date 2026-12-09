import RamanujansPackage.Spine.Literature.Main

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Literature

example (F : RSFamily) (W : OpenWX01 F) :
    AHVRPNT → RSLocalL1Bound F :=
  AHVRPNT_RS_SPECIALISATION_LITERATURE_CONDITIONAL F W

example (F : RSFamily) (L : RSClassicalInputs F) (W : OpenWX01 F) :
    AHVRPNT → RSLocalL1Bound F ∧ RAMANUJAN_1_4 F :=
  RAMANUJAN_1_4_LITERATURE_CONDITIONAL F L W

end RamanujansPackage.Literature

-- Native work-check only. Expectations are not observed audit results.
#print axioms RamanujansPackage.Literature.AHVRPNT_RS_SPECIALISATION_LITERATURE_CONDITIONAL
#print axioms RamanujansPackage.Literature.RAMANUJAN_1_4_LITERATURE_CONDITIONAL
