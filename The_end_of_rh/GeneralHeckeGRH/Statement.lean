import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- All represented normalized unitary GL(1) L-functions.
Literal all-number-field Hecke coverage is a separate obligation. -/
abbrev GENERAL_HECKE_GRH (H : StripLFamily) : Prop := H.RH

end TheEndOfRH
