import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- RH for represented, normalized motivic L-functions holomorphic on the strip.
No general existence of motivic L-functions or automorphy is asserted. -/
abbrev MOTIVIC_RH (M : StripLFamily) : Prop := M.RH

end TheEndOfRH
