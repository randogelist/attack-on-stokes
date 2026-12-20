import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! Every root of the monic binomial is integral. Its factorization therefore
descends to the ring of integers and survives reduction by a ring map. -/

set_option autoImplicit false

namespace FrontierPrime.SC
open NumberField

theorem integral_split (K : Type) [Field K] [NumberField K] {k d : ℕ} (hk : 0 < k)
    (hs : (Polynomial.X ^ k - Polynomial.C (d : K) : Polynomial K).Splits) :
    (Polynomial.X ^ k - Polynomial.C (d : 𝓞 K) : Polynomial (𝓞 K)).Splits := by
  refine Polynomial.Splits.of_splits_map_of_injective
    (i := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective ?_ ?_
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_natCast]
    exact hs
  · intro a ha
    have hi : IsIntegral (𝓞 K) a := by
      refine ⟨Polynomial.X ^ k - Polynomial.C (d : 𝓞 K),
        Polynomial.monic_X_pow_sub_C _ hk.ne', ?_⟩
      rw [Polynomial.eval₂_eq_eval_map]
      exact Polynomial.isRoot_of_mem_roots ha
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    exact ⟨y, hy⟩

theorem reduce_split (K : Type) [Field K] [NumberField K] {k d q : ℕ}
    (hk : 0 < k)
    (hs : (Polynomial.X ^ k - Polynomial.C (d : K) : Polynomial K).Splits)
    (f : 𝓞 K →+* ZMod q) :
    (Polynomial.X ^ k - Polynomial.C (d : ZMod q) : Polynomial (ZMod q)).Splits := by
  have h := (integral_split K hk hs).map f
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_natCast] at h
  exact h

end FrontierPrime.SC
