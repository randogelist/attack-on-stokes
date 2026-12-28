import HilbertXII.Dirichlet.Spine.Projection

/-! BX110. Symbolic checks of the specializations after the local input.
The finite reductions at the stated primes are also tested in Examples.cjs. -/
noncomputable section
namespace HilbertXII.Dirichlet.Examples
open scoped IsMulCommutative

section
variable {K H P : Type*} [Field K] [Field H] [Field P]
  [Algebra K H] [Algebra H P] [Algebra K P] [IsScalarTower K H P]
  [FiniteDimensional H P] [IsGalois H P] [CharZero H]

/-- The nonzero quadratic test only needs that the radical is already downstairs. -/
theorem quadratic_row (ι : H →+* ℂ) (z : H) (hz : z ^ 2 = 5)
    (g : H ≃ₐ[K] H) :
    (algebraMap H P z) ^ 4 = 25 ∧
    (orbit K ι (normalizedTrace K H P (algebraMap H P z)) g = ι z ∨
     orbit K ι (normalizedTrace K H P (algebraMap H P z)) g = -ι z) := by
  constructor
  · rw [show 4 = 2 * 2 by decide, pow_mul, ← map_pow, hz, map_ofNat]
    norm_num
  · rw [normalizedTrace_algebraMap]
    have he : (g z) ^ 2 = z ^ 2 := by rw [← map_pow, hz, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> simp [orbit, h]

/-- Averaging any radical moved by a nontrivial scalar in H gives zero.
This includes the fourth-root test once its relative action is supplied. -/
theorem zero_projection (y : P) (τ : P ≃ₐ[H] P) (c : H) (hc : c ≠ 1)
    (hτ : τ y = c • y) :
    normalizedTrace K H P y = 0 := by
  have he : Algebra.trace H P (τ y) = Algebra.trace H P y := by
    apply (algebraMap H P).injective
    rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun g : P ≃ₐ[H] P => g y)
  rw [hτ, map_smul, smul_eq_mul] at he
  have hz : Algebra.trace H P y = 0 :=
    (mul_eq_zero.mp (show (c - 1) * Algebra.trace H P y = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hc)
  rw [normalizedTrace_apply, hz, mul_zero]

end

/-- The radicands in (181). The branch choice is an independent input. -/
theorem cubic_radicals (u v U d t : ℂ) (hu : U ^ 3 = u * v * u) (ht : t ^ 2 = d) :
    U ^ 6 = (u ^ 2 * v) ^ 2 ∧ t ^ 6 = d ^ 3 ∧
    (U*t) ^ 6 = (u ^ 2 * v) ^ 2 * d ^ 3 := by
  have ha : U ^ 6 = (u ^ 2 * v) ^ 2 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, hu]
    ring
  have hb : t ^ 6 = d ^ 3 := by rw [show 6 = 2 * 3 by decide, pow_mul, ht]
  exact ⟨ha, hb, by rw [mul_pow, ha, hb]⟩

theorem cubic_product (U V t a b ab : ℂ)
    (ha : a = (U + V) / 2) (hb : b = t) (hab : ab = (U + V) * t / 2) :
    (1 + 2*a + b + 2*ab) / 6 = (1 + U + V) * (1 + t) / 6 := by
  rw [ha, hb, hab]
  ring

end HilbertXII.Dirichlet.Examples
end
