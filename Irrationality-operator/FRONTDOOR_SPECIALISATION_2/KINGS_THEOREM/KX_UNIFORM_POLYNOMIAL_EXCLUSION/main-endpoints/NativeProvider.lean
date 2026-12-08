import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_03.CanonicalExceptionalSet

/-! KX05 standalone source. All upstream conditions remain explicit.
No native work pass is claimed by this new source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Stable provider name. KX04 is the only mathematical premise;
there is no independent unresolved KX05 supplication. -/
theorem kx05_native_of_fibers
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFib : KX04) : KX05Endpoint K :=
  kx05_endpoint_of_fibers K hFib

theorem kx05_native_badCodes_countable
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFib : KX04) (b : ℕ) (hb : 2 ≤ b) :
    (kx05BadCodes K b).Countable :=
  kx05_badCodes_countable_of_endpoint K (kx05_native_of_fibers K hFib) b hb

/-- Optional compatibility route for receivers consuming the older
uniform real-parameter exclusion contract. -/
theorem kx05_native_uniform_of_fibers
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hAdmission : CoarseCodeAdmission) (hFib : KX04) :
    UniformAlgebraicIndependence K :=
  kx05_uniform_canonical_of_endpoint K hAdmission
    (kx05_native_of_fibers K hFib)

end NumberTheory.FrontdoorSpecialisation2.Kings
