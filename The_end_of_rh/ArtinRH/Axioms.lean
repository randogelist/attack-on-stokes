import UniversalRH.AxiomaticContext

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RHAX05: signed local-order realization of Brauer induction for the
selected finite-image Artin family. No Artin RH is admitted. -/
axiom RHAX05_BRAUER_ORDERS :
  BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin

end TheEndOfRH.RHAxioms
