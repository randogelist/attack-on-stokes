import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- RH for the represented finite-order Hecke factors over number fields.
The finite-order and all-field realization is explicit in the provider layer. -/
abbrev FINITE_HECKE_GRH (H : StripLFamily) : Prop := H.RH

end TheEndOfRH
