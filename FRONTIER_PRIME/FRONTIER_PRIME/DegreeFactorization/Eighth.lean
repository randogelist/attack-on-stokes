import FRONTIER_PRIME.SplittingCriterion.Degree

namespace FrontierPrime.DF
set_option autoImplicit false

private theorem eighth_square {K : Type} [Field K] {u : K}
    (hu : IsPrimitiveRoot u 8) : (u + u⁻¹) ^ 2 = 2 := by
  have hu0 : u ≠ 0 := hu.ne_zero (by decide)
  have hprim : IsPrimitiveRoot (u ^ 4) 2 :=
    hu.pow_of_dvd (p := 4) (by decide) (by decide)
  have hu4 : u ^ 4 = -1 := hprim.eq_neg_one_of_two_right
  apply mul_right_cancel₀ (pow_ne_zero 2 hu0)
  calc
    (u + u⁻¹) ^ 2 * u ^ 2 = (u ^ 2 + 1) ^ 2 := by
      rw [← mul_pow, add_mul, inv_mul_cancel₀ hu0, pow_two u]
    _ = u ^ 4 + 2 * u ^ 2 + 1 := by ring
    _ = 2 * u ^ 2 := by rw [hu4]; ring

/-- An automorphism fixing a primitive eighth root fixes both square
roots of 2, hence the half-power of any m-th root of 2 for even m. -/
theorem fixes_half_power {K : Type} [Field K] [NumberField K] {m : ℕ}
    (hm : 2 ∣ m) (a : K) (ha : a ^ m = 2) (σ : K ≃ₐ[ℚ] K)
    (u : K) (hu : IsPrimitiveRoot u 8) (hs : σ u = u) :
    (σ a / a) ^ (m / 2) = 1 := by
  have hhalf : (a ^ (m / 2)) ^ 2 = 2 := by
    rw [← pow_mul, Nat.div_mul_cancel hm, ha]
  have hn : a ^ (m / 2) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hhalf
    exact (by norm_num : (2 : K) ≠ 0) hhalf.symm
  have hprod :
      (a ^ (m / 2) - (u + u⁻¹)) * (a ^ (m / 2) + (u + u⁻¹)) = 0 := by
    calc
      _ = (a ^ (m / 2)) ^ 2 - (u + u⁻¹) ^ 2 := by ring
      _ = 0 := by rw [hhalf, eighth_square hu, sub_self]
  have hfix : σ (a ^ (m / 2)) = a ^ (m / 2) := by
    rcases mul_eq_zero.mp hprod with hp | hp
    · rw [sub_eq_zero.mp hp, map_add, map_inv₀, hs]
    · have hneg : a ^ (m / 2) = -(u + u⁻¹) := by linear_combination hp
      rw [hneg, map_neg, map_add, map_inv₀, hs]
  rw [div_pow, ← map_pow, hfix, div_self hn]

end FrontierPrime.DF
