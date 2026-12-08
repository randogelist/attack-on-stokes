import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.«main-endpoints».ConditionalEndpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_03.SuperlacunaryGrowth_uncompiled

/-! Unconditional AX05 candidate assembled from the conditional subspine
with both sub-axioms supplied as theorem terms. No research premise.
Native compilation is still to be established. -/

namespace NumberTheory.FrontdoorSpecialisation2

/-- Frozen AX05 endpoint, with both growth sub-axioms discharged. -/
theorem ax05_native : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE :=
  ax05_of_subaxioms ax05_subax_weight_lower_native
    ax05_subax_denom_geometric_native

end NumberTheory.FrontdoorSpecialisation2
