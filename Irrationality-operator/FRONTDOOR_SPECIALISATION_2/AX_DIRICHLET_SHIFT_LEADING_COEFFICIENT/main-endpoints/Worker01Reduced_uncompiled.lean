import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.ConditionalEndpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_01.LeastCoefficient_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_04.Worker01NormalizedRemainder_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_05.EventualLowerBound_uncompiled

/-! Independent worker-01 reduced AX03 assembly.

The frozen AX03 bridge remains unchanged. The least surviving coefficient,
normalized remainder, and geometric eventual lower bound are provided by
proof candidates; only the cubic majorant and exact shifted HasSum identity
remain explicit local inputs. Neither input asserts the AX03 conclusion.

This module is deliberately isolated from the implementations of SUBAX02
and SUBAX03 and from the original full AX03 construction. Native work-check
of all imported proofs is still required. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax03_worker01_sub01_provider : AX03_SUBAX_01 :=
  ax03_leastCoefficient

theorem ax03_worker01_sub05_provider : AX03_SUBAX_05 :=
  ax03_eventualLowerBound

/-- AX03 with only the two analytic inputs retained. -/
theorem ax03_worker01_of_majorant_and_expansion
    (h02 : AX03_SUBAX_02)
    (h03 : AX03_SUBAX_03) :
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT :=
  AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_of_subaxioms
    ax03_worker01_sub01_provider h02 h03
    ax03_worker01_sub04_native ax03_worker01_sub05_provider

end NumberTheory.FrontdoorSpecialisation2
