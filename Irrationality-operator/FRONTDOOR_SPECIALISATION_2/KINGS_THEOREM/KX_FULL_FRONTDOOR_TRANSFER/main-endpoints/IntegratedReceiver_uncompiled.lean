import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_04.IsolationReceiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».NativeProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.«main-endpoints».NativeProvider_uncompiled

/-! KX07 upstream integration candidate. Its native work check is separate
from the already recorded KX07 local pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Candidate integration of the actual KX01, KX04, KX05, KX06, and KX07
theorem terms. This leaves exactly the KX03 endpoint as an explicit input. -/
theorem kx07_from_isolation
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hIso : KX03) :
    KINGS_THEOREM_TARGET K :=
  kx07_from_isolation_and_trdeg K hIso (kx06_native_candidate K)

/-- The single remaining analytical bridge, expressed in the exact aligned
KX03 contract and fed by the KX01 and KX02 native source providers. -/
theorem kx07_from_isolation_bridge
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hBridge : KX03IsolationBridge) :
    KINGS_THEOREM_TARGET K :=
  kx07_from_isolation K
    (kx03_endpoint_of_bridge kx01_native kx02_native hBridge)

end NumberTheory.FrontdoorSpecialisation2.Kings
