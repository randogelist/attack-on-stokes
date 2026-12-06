import OddZetaConditional.Zeta3AsymptoticBridge

/-!
# The asymptotic size of an actual dyadic block of determinant roots

This bridge is constructed after the actual fourth-power error limit
passed both assigned native workers at source
29a745fa6e566500739f54168bb78cd4c0466b29.

The exact block identity and the cofinal map n -> 2*n give the limit
n^4 * (r_(2*n) - r_n) -> 15/16. This is a block statement; no
asymptotic for an individual consecutive-root increment is asserted.

PREPARED_SOURCE: static preparation only; native acceptance of this
new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3DyadicAsymptoticBridge

open Filter
open scoped Topology
open Zeta3ErrorEnvelopeEdge (scaledError)

private theorem doubling_tendsto_atTop :
    Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro N
  refine ⟨N, ?_⟩
  intro n hn
  omega

/-- The normalized dyadic block is exactly a difference of two
normalized actual errors, with the second divided by 2^4. -/
theorem dyadic_scaled_identity (n : ℕ) :
    (n : ℝ) ^ 4 *
        ((determinantRoot 3 (2 * n) : ℝ) - (determinantRoot 3 n : ℝ)) =
      scaledError n - scaledError (2 * n) / 16 := by
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  unfold scaledError
  rw [hcast]
  ring

/-- A dyadic block of the actual rational roots has exact leading
size 15/(16*n^4). -/
theorem dyadic_scaled_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 *
      ((determinantRoot 3 (2 * n) : ℝ) - (determinantRoot 3 n : ℝ)))
      atTop (𝓝 (15 / 16 : ℝ)) := by
  have hdouble : Tendsto (fun n : ℕ => scaledError (2 * n))
      atTop (𝓝 1) :=
    Zeta3AsymptoticBridge.scaledError_tendsto.comp doubling_tendsto_atTop
  have hlimit : Tendsto
      (fun n : ℕ => scaledError n - scaledError (2 * n) / 16)
      atTop (𝓝 ((1 : ℝ) - 1 / 16)) :=
    Zeta3AsymptoticBridge.scaledError_tendsto.sub
      (hdouble.div_const (16 : ℝ))
  have hfun : (fun n : ℕ => (n : ℝ) ^ 4 *
      ((determinantRoot 3 (2 * n) : ℝ) - (determinantRoot 3 n : ℝ))) =
      (fun n : ℕ => scaledError n - scaledError (2 * n) / 16) := by
    funext n
    exact dyadic_scaled_identity n
  have hconstant : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
  rw [hfun]
  rw [hconstant] at hlimit
  exact hlimit

end AttackOnZeta.Zeta3DyadicAsymptoticBridge
