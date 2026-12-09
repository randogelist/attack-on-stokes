import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

theorem GALOIS_TO_ABELIAN (h : GALOIS_DEDEKIND_RH) :
    ABELIAN_DEDEKIND_RH := by
  intro K _ _ hK
  exact h K hK.1

end TheEndOfRH
