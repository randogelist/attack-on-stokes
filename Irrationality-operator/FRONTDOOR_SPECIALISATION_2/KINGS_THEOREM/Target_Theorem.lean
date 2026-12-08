import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.SUB_PACKAGE_MAIN

/-! Second main theorem of FDSP_2. The target proposition is frozen;
this initial capstone is conditional, with every provider explicit.
No theorem-level closure or native pass is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

theorem KINGS_THEOREM
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hSum : FullRangeSummability)
    (hAI : UniformAlgebraicIndependence K)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_of_providers K hFrontdoor hSum hAI hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
