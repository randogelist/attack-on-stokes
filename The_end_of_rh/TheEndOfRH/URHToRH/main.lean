import TheEndOfRH.URHToRH.Spine.Dirichlet
import UniversalRH.AxiomaticContext

set_option autoImplicit false

namespace TheEndOfRH.URHToRH

open TheEndOfRH.RHAxioms

/-- Selected Universal RH implies Mathlib's Riemann hypothesis.
The family data are fixed by RHAX00_FAMILY_DATA. The literal Dirichlet
inclusion is constructed by the canonical family. -/
theorem URH_TO_RH (hURH : UNIVERSAL_RH selectedUniversal) : CLASSICAL_RH :=
  Spine.classical_of_canonical selectedFamilies hURH

end TheEndOfRH.URHToRH
