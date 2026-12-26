import TheEndOfRH.URHEndpoint.Spine.Grand
import UniversalRH.AxiomaticContext

/-!
# Universal RH restricted to the selected Grand family

The chosen family data come from RHAX00_FAMILY_DATA. The existing
selectedGrandEmbedding uses the Grand tag of selectedUniversal.
Universal RH remains an explicit hypothesis.
-/

set_option autoImplicit false

namespace TheEndOfRH.URHEndpoint

open TheEndOfRH.RHAxioms

theorem URH_TO_GRAND (hURH : UNIVERSAL_RH selectedUniversal) :
    GRAND_RH selectedFamilies.grand :=
  Spine.grandCriticalLine selectedGrandEmbedding hURH

end TheEndOfRH.URHEndpoint
