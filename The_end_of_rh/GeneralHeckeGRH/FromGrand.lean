import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

theorem GRAND_TO_GENERAL_HECKE (F : LanglandsFamily) (H : StripLFamily)
    (C : ZeroCover H.marked (grandMarked F))
    (h : GRAND_RH F) : GENERAL_HECKE_GRH H :=
  restrictRH C h

end TheEndOfRH
