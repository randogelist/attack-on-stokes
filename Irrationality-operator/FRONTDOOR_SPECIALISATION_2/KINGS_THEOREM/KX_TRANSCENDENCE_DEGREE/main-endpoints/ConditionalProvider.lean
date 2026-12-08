import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.«main-endpoints».Endpoint

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Expose the exact coarse transfer contract without importing the
unverified cardinality implementation. -/
theorem kx06_endpoint_of_transfer (K : Type*) [Field K] [Algebra K ℂ]
    (hTrdeg : TrdegTransfer K) : KX06 K :=
  hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
