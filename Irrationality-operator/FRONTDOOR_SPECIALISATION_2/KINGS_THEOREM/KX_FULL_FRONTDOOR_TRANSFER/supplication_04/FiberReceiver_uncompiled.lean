import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.NATIVE_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».NativeProvider

/-! KX07 upstream integration candidate. Its native work check is separate
from the already recorded KX07 local pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Replace the KX01 condition and derive KX05 from countable polynomial
fibers. This receiver intentionally does not import unverified KX04 or KX06
implementations; their endpoint outputs remain explicit. -/
theorem kx07_from_fibers_and_trdeg
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFib : KX04) (hTrdeg : KX06 K) :
    KINGS_THEOREM_TARGET K :=
  kx07_native_of_upstream K kx01_native
    (kx05_endpoint_of_fibers K hFib) hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
