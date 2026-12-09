import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

theorem ALL_FIELD_TO_GALOIS (h : ALL_FIELD_DEDEKIND_RH) :
    GALOIS_DEDEKIND_RH := by
  intro K _ _ _
  exact h K

end TheEndOfRH
