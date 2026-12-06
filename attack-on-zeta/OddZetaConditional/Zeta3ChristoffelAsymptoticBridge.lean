import OddZetaConditional.Zeta3ChristoffelEdge
import OddZetaConditional.Zeta3AsymptoticBridge

/-!
# Actual Christoffel kernel and its fourth-power growth

The finite inverse-matrix identity is specialized at the actual zeta
value, then connected to the accepted fourth-power error limit.
The finite edge passed both assigned native workers at source
eb5d89e1f9e5a1e9c5839eae8377284dda61b26d; the actual asymptotic bridge
passed both workers at source 29a745fa6e566500739f54168bb78cd4c0466b29.

The exact reciprocal identity holds at every natural order, including
zero. The limit has no arithmetic cofinality or denominator premise.

PREPARED_SOURCE: static preparation only; native acceptance of this
new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ChristoffelAsymptoticBridge

open Filter
open scoped BigOperators Matrix Topology
open Zeta3MomentQuadratic (root momentMatrix)
open Zeta3ChristoffelEdge (onesVector)
open Zeta3ErrorEnvelopeEdge (scaledError)

/-- The inverse moment quadratic form for evaluation at one, at the
actual zeta value. -/
def actualKernel (n : ℕ) : ℝ :=
  onesVector n ⬝ᵥ ((momentMatrix n (oddZeta 1))⁻¹ *ᵥ onesVector n)

/-- The actual inverse quadratic form is the reciprocal of the
unchanged determinant approximation error, at every order. -/
theorem actualKernel_eq_inverse_error (n : ℕ) :
    actualKernel n =
      1 / (oddZeta 1 - (determinantRoot 3 n : ℝ)) := by
  change onesVector n ⬝ᵥ
      ((momentMatrix n (oddZeta 1))⁻¹ *ᵥ onesVector n) =
    1 / (oddZeta 1 - root n)
  apply Zeta3ChristoffelEdge.ones_inverse_quadratic
  change (determinantRoot 3 n : ℝ) < oddZeta 1
  exact Zeta3AnalyticAdmission.determinantRoot_lt_zeta3 n

/-- Fourth-power normalization of the kernel is the reciprocal of the
normalized error. Totalized division makes this exact also at zero. -/
theorem actualKernel_normalized (n : ℕ) :
    actualKernel n / (n : ℝ) ^ 4 = (scaledError n)⁻¹ := by
  rw [actualKernel_eq_inverse_error, div_div]
  change 1 / ((oddZeta 1 - (determinantRoot 3 n : ℝ)) * (n : ℝ) ^ 4) =
    ((n : ℝ) ^ 4 * (oddZeta 1 - (determinantRoot 3 n : ℝ)))⁻¹
  rw [mul_comm (oddZeta 1 - (determinantRoot 3 n : ℝ)) ((n : ℝ) ^ 4),
    one_div]

/-- The actual Christoffel kernel grows with exact leading term n^4. -/
theorem actualKernel_normalized_tendsto :
    Tendsto (fun n : ℕ => actualKernel n / (n : ℝ) ^ 4)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (scaledError n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using
      Zeta3AsymptoticBridge.scaledError_tendsto.inv₀
        (by norm_num : (1 : ℝ) ≠ 0)
  have hfun : (fun n : ℕ => actualKernel n / (n : ℝ) ^ 4) =
      (fun n : ℕ => (scaledError n)⁻¹) := by
    funext n
    exact actualKernel_normalized n
  rw [hfun]
  exact hinv

end AttackOnZeta.Zeta3ChristoffelAsymptoticBridge
