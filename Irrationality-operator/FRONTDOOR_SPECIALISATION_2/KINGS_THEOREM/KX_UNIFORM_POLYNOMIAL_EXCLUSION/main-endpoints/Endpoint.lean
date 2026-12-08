import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Conditions

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Exact full-code algebraic-independence condition consumed by the
compiled coarse capstone. The older uniform-real-exclusion endpoint
remains available as a derived compatibility theorem. -/
abbrev KX05Endpoint (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  CoarseFullCodeIndependence K

end NumberTheory.FrontdoorSpecialisation2.Kings
