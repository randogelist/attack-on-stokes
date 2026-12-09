import TheEndOfRH.Endpoints

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- AX15: independent one-point projection, not the admitted sharp axiom. -/
theorem MASTER_SEMANTIC_TO_SHARP_AHVRPNT (U : UniversalCompletedLFamily)
    (h : MASTER_CONJECTURE_SEMANTIC U) : SHARP_AHVRPNT :=
  MasterPackage.SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT
    (h .onePoint)

end TheEndOfRH
