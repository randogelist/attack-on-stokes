import UniversalRH.AxiomaticContext

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RHAX01: zero coverage of the selected Hecke family by Grand.
No Grand RH or Hecke GRH assertion is admitted. -/
axiom RHAX01_GRAND_HECKE_COVER :
  ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand)

end TheEndOfRH.RHAxioms
