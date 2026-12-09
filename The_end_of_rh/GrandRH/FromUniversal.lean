import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- AX07: exact existing Grand receiver. -/
theorem UNIVERSAL_TO_GRAND (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) (C : GrandSubfamilyEmbedding F U)
    (h : UNIVERSAL_RH U) : GRAND_RH F :=
  UNIVERSAL_RH_PLUS_TO_GRAND_RH_PLUS C h

end TheEndOfRH
