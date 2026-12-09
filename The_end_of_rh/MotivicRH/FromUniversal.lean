import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

theorem UNIVERSAL_TO_MOTIVIC (U : UniversalCompletedLFamily)
    (M : StripLFamily) (C : ZeroCover M.marked U)
    (h : UNIVERSAL_RH U) : MOTIVIC_RH M :=
  restrictRH C h

end TheEndOfRH
