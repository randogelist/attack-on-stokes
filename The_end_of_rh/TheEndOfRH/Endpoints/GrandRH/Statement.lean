import LanglandsAssembly.LanglandsCompletion

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Exact existing Grand RH-plus endpoint for the represented Langlands family. -/
abbrev GRAND_RH (F : LanglandsFamily) : Prop := GRAND_RH_PLUS F

end TheEndOfRH
