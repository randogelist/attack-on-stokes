import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- The literal sharp reconstruction statement, NOT the admitted inhabitant
ahvrpntUnconditional. This endpoint is a conclusion of Master. -/
abbrev SHARP_AHVRPNT : Prop :=
  AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL

end TheEndOfRH
