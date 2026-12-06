import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal AHVR envelope to the native zeta-three denominator interface

This module takes a precise square-root error estimate for Mathlib's literal
Chebyshev `psi` as an explicit input. Supplying that input from full AHVR is a
separate project endpoint/projection; no axiom is declared in this module.

The proof uses the pinned Mathlib theorem
`_root_.isLittleO_log_rpow_rpow_atTop` at exponent `1/2` and derives the relative
Chebyshev bound directly. No ordinary prime-counting PNT is introduced.

Prepared for Lean 4.33.0 / Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Source preparation is not a compiler result; the assigned worker must check it.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Zeta3Native

/--
The explicit principal square-root error envelope required from full AHVR,
after identifying its principal arithmetic statistic with the literal `psi`.
The constants are independent of `x`; no effective convergence threshold is
asserted by this proposition alone.
-/
def PrincipalSquareRootBound : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
    ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| ≤ C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)

/--
A principal AHVR square-root envelope eventually fits every positive relative
error budget. The shifted logarithm is bounded by twice `log x` once
`log x ≥ L`; the remaining logarithmic square is little-o of `sqrt x`.
-/
theorem eventually_abs_psi_sub_le_of_principalSquareRootBound
    (hAHVR : PrincipalSquareRootBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ ε * x := by
  rcases hAHVR with ⟨L, C, hL, hC, hbound⟩
  have hlog :
      (fun x : ℝ => (Real.log x) ^ (2 : ℕ)) =o[atTop]
        (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
    simpa only [Real.rpow_two] using
      (_root_.isLittleO_log_rpow_rpow_atTop (2 : ℝ)
        (show (0 : ℝ) < 1 / 2 by norm_num))
  have hscaled :
      (fun x : ℝ => (4 * C) * (Real.log x) ^ (2 : ℕ)) =o[atTop]
        (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    hlog.const_mul_left (4 * C)
  have hsmall :
      ∀ᶠ x : ℝ in atTop,
        ‖(4 * C) * (Real.log x) ^ (2 : ℕ)‖ ≤ ε * ‖x ^ (1 / 2 : ℝ)‖ :=
    hscaled.bound hε
  have hlogLarge : ∀ᶠ x : ℝ in atTop, L ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop L)
  filter_upwards [hsmall, hlogLarge, eventually_gt_atTop (1 : ℝ)]
    with x hxsmall hxlog hx
  have hxpos : 0 < x := lt_trans (by norm_num) hx
  have hlognonneg : 0 ≤ Real.log x := hL.trans hxlog
  have hshift : (L + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hxlog hL,
      mul_le_mul_of_nonneg_right hxlog hlognonneg]
  have hsqrt : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hscalednonneg : 0 ≤ (4 * C) * (Real.log x) ^ (2 : ℕ) :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hxsmall' : (4 * C) * (Real.log x) ^ (2 : ℕ) ≤ ε * x ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hscalednonneg,
      abs_of_nonneg hsqrt] using hxsmall
  calc
    |Chebyshev.psi x - x| ≤
        C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ) := hbound x hx
    _ ≤ C * (4 * (Real.log x) ^ 2) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hC) hsqrt
    _ = ((4 * C) * (Real.log x) ^ (2 : ℕ)) * x ^ (1 / 2 : ℝ) := by ring
    _ ≤ (ε * x ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hxsmall' hsqrt
    _ = ε * x := by
      rw [mul_assoc, ← Real.rpow_add hxpos]
      norm_num

/--
The native denominator bridge can consume this eventual one-sided estimate
without an intervening theorem about the prime-counting function.
-/
theorem eventually_psi_le_linear_of_principalSquareRootBound
    (hAHVR : PrincipalSquareRootBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  filter_upwards [eventually_abs_psi_sub_le_of_principalSquareRootBound hAHVR ε hε]
    with x hx
  have hsub : Chebyshev.psi x - x ≤ ε * x :=
    (le_abs_self (Chebyshev.psi x - x)).trans hx
  calc
    Chebyshev.psi x = (Chebyshev.psi x - x) + x := by ring
    _ ≤ ε * x + x := by
      simpa only [add_comm] using (add_le_add_right hsub x)
    _ = (1 + ε) * x := by ring

end Zeta3Native
