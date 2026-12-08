import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_04.FiberReceiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».NativeProvider

/-! KX07 upstream integration candidate. Its native work check is separate
from the already recorded KX07 local pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- The KX04 public bridge derives the countable zero fibers. Only the
isolation and transcendence-degree outputs remain explicit at this stage. -/
theorem kx07_from_isolation_and_trdeg
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hIso : KX03) (hTrdeg : KX06 K) :
    KINGS_THEOREM_TARGET K :=
  kx07_from_fibers_and_trdeg K (kx04_native hIso) hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
