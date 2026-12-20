import FRONTIER_PRIME.EffectiveSplitting.Inputs

namespace FrontierPrime.SC
set_option autoImplicit false

/-- Two roots of the same power equation with a common nonzero residue
agree when the exponent is nonzero in the residue field. -/
theorem lift_unique {R F : Type} [CommRing R] [IsDomain R] [Field F]
    (f : R →+* F) {k : ℕ} {a b : R} (hk : (k : F) ≠ 0) (ha : f a ≠ 0)
    (hp : a ^ k = b ^ k) (he : f a = f b) : a = b := by
  have h := geom_sum₂_mul a b k
  rw [hp, sub_self] at h
  rcases mul_eq_zero.mp h with hs | hab
  · have hz := congrArg f hs
    rw [RingHom.map_geom_sum₂, ← he, geom_sum₂_self, map_zero] at hz
    exact False.elim ((mul_ne_zero hk (pow_ne_zero (k - 1) ha)) hz)
  · exact sub_eq_zero.mp hab

end FrontierPrime.SC
