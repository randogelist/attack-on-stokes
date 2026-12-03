import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace AttackOnStokes.Bridges.FourierScale

/-- The first cosine zero defining π/2 lies in [1, 2]. -/
private theorem one_le_pi : 1 ≤ Real.pi :=
  let θ := Classical.choose Real.exists_cos_eq_zero
  have hθ : 1 ≤ θ := (Classical.choose_spec Real.exists_cos_eq_zero).1.1
  hθ.trans (le_mul_of_one_le_left (zero_le_one.trans hθ) one_le_two)

/-- Angular frequency bounds the corresponding cycle frequency. -/
theorem one_le_two_pi : 1 ≤ 2 * Real.pi :=
  one_le_mul_of_one_le_of_one_le one_le_two one_le_pi

/-- A unit cycle frequency has squared angular frequency at least one. -/
theorem one_le_four_pi_sq : 1 ≤ 4 * Real.pi ^ 2 :=
  one_le_mul_of_one_le_of_one_le Nat.one_le_ofNat (one_le_pow₀ one_le_pi)

end AttackOnStokes.Bridges.FourierScale
