import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace AttackOnStokes.Bridges.FourierScale

/-- A unit cycle frequency has squared angular frequency at least one.
The first zero of cosine defining π/2 lies in [1, 2]. -/
theorem one_le_four_pi_sq : 1 ≤ 4 * Real.pi ^ 2 :=
  let θ := Classical.choose Real.exists_cos_eq_zero
  have hθ : 1 ≤ θ := (Classical.choose_spec Real.exists_cos_eq_zero).1.1
  have hπ : 1 ≤ Real.pi :=
    hθ.trans (le_mul_of_one_le_left (zero_le_one.trans hθ) one_le_two)
  one_le_mul_of_one_le_of_one_le Nat.one_le_ofNat (one_le_pow₀ hπ)

end AttackOnStokes.Bridges.FourierScale
