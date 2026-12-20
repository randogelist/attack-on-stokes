import FRONTIER_PRIME.SplittingCriterion.Degree

/-! A primitive root generates the roots of every order dividing its order.
For coprime orders, transitivity on the product lets us fix the first
primitive root while moving the second. -/

set_option autoImplicit false

namespace FrontierPrime.DF

theorem fixes_subroots {K : Type} [Field K] [NumberField K] {s : ℕ}
    (hs : 0 < s) {g : K} (hg : IsPrimitiveRoot g s)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ g = g) {d : ℕ} (hd : d ∣ s)
    {x : K} (hx : x ^ d = 1) : σ x = x := by
  letI : NeZero s := ⟨hs.ne'⟩
  have hxs : x ^ s = 1 := by
    obtain ⟨j, hj⟩ := hd
    rw [hj, pow_mul, hx, one_pow]
  obtain ⟨j, _, hj⟩ := hg.eq_pow_of_pow_eq_one hxs
  rw [← hj, map_pow, hσ]

theorem coprime_action {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (hc : Nat.Coprime s n)
    {g z w : K} (hg : IsPrimitiveRoot g s) (hz : IsPrimitiveRoot z n)
    (hw : IsPrimitiveRoot w n) :
    ∃ σ : K ≃ₐ[ℚ] K, σ g = g ∧ σ z = w := by
  have hprod {u : K} (hu : IsPrimitiveRoot u n) :
      IsPrimitiveRoot (g * u) (s * n) := by
    rw [IsPrimitiveRoot.iff_orderOf, hg.eq_orderOf, hu.eq_orderOf]
    apply (Commute.all g u).orderOf_mul_eq_mul_orderOf_of_coprime
    rwa [← hg.eq_orderOf, ← hu.eq_orderOf]
  obtain ⟨σ, hσ⟩ := SC.primitive_transitive (Nat.mul_pos hs hn) (hprod hz) (hprod hw)
  have hgn : σ (g ^ n) = g ^ n := by
    calc
      σ (g ^ n) = σ ((g * z) ^ n) := by rw [mul_pow, hz.pow_eq_one, mul_one]
      _ = (g * w) ^ n := by rw [map_pow, hσ]
      _ = g ^ n := by rw [mul_pow, hw.pow_eq_one, mul_one]
  have hg' : σ g = g :=
    fixes_subroots hs (hg.pow_of_coprime n hc.symm) σ hgn (dvd_refl s) hg.pow_eq_one
  rw [map_mul, hg'] at hσ
  exact ⟨σ, hg', mul_left_cancel₀ (hg.ne_zero hs.ne') hσ⟩

end FrontierPrime.DF
