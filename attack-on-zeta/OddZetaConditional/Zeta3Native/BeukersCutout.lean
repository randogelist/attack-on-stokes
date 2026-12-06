/-
Definitions adapted from Junqi Liu and Jujian Zhang's formalization of
the irrationality of zeta(3), distributed under Apache-2.0:
https://github.com/ahhwuhu/zeta_3_irrational/tree/e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1

Stage 1 native interface: this file defines the actual objects, proves
the Mathlib zeta identification, and states the retained source endpoints
as a proposition-valued structure. It declares no global axiom.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators

namespace Zeta3Native

/-- The actual real value of zeta at three, with the original index convention. -/
def zetaThree : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- The native Mathlib least common multiple of the integers from one to `n`. -/
def denominator (n : ℕ) : ℕ := Nat.lcmUpto n

/-- The original `d (Finset.Icc 1 n)` denotes this same denominator. -/
theorem denominator_eq_finset_lcm (n : ℕ) :
    denominator n = (Finset.Icc 1 n).lcm id := rfl

/-- Exact Rodrigues expression used by the original source, including its sign convention. -/
def shiftedLegendre (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((n.factorial : ℝ)⁻¹) *
    Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)

/-- The original signed double integral `JJ`, with no change of polynomial convention. -/
def beukersIntegral (n : ℕ) : ℝ :=
  ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
    (-(x.1 * x.2).log / (1 - x.1 * x.2) *
      (shiftedLegendre n).eval x.1 * (shiftedLegendre n).eval x.2)

/-- The original positive triple-integral expression `JJ'`. -/
def beukersTripleIntegral (n : ℕ) : ℝ :=
  ∫ (x : ℝ × ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
    (x.2.1 * (1 - x.2.1) * x.2.2 * (1 - x.2.2) * x.1 * (1 - x.1) /
      (1 - (1 - x.2.1 * x.2.2) * x.1)) ^ n /
      (1 - (1 - x.2.1 * x.2.2) * x.1)

/-- Mathlib identifies the real series with its actual complex Riemann-zeta value. -/
theorem riemannZeta_three_eq :
    riemannZeta (3 : ℂ) = (zetaThree : ℂ) := by
  unfold zetaThree
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]
  simp_rw [← Complex.ofReal_natCast]
  norm_cast
  all_goals simp [Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- The real-part endpoint used by an ordinary `Irrational` conclusion. -/
theorem riemannZeta_three_re_eq :
    (riemannZeta (3 : ℂ)).re = zetaThree := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re riemannZeta_three_eq

/--
Exact retained endpoints of the original source, before its PNT-dependent tail.

`linear_int` is the pointwise witness form of upstream `linear_int`:
the upstream integer-valued functions are evaluated at the same `n`.
`integral_transfer`, `positive`, and `upper_bound` are upstream
`JJ_eq_form`, `JJ_pos`, and `JJ_upper`, respectively.

This structure does not assert irrationality, convergence of cleared forms,
or any denominator-growth estimate. A Stage 1 instance is an explicitly
retained external input until these source proofs are replayed natively.
-/
structure RetainedBeukersEndpoints : Prop where
  linear_int : ∀ n : ℕ, ∃ a b : ℤ,
    (denominator n : ℝ) ^ 3 * beukersIntegral n =
      (a : ℝ) + (b : ℝ) * (denominator n : ℝ) ^ 3 * zetaThree
  integral_transfer : ∀ n : ℕ,
    beukersIntegral n = beukersTripleIntegral n
  positive : ∀ n : ℕ, 0 < beukersIntegral n
  upper_bound : ∀ n : ℕ,
    beukersIntegral n ≤ 2 * (1 / 24 : ℝ) ^ n * zetaThree

namespace RetainedBeukersEndpoints

/--
Repackage the exact upstream integer witnesses in the usual `A * zetaThree + B`
order. The extra factor `denominator n ^ 3` in the zeta coefficient is retained
inside the integer `A`; no stronger integrality claim is introduced.
-/
theorem cleared_integer_linear_form (h : RetainedBeukersEndpoints) (n : ℕ) :
    ∃ A B : ℤ, (denominator n : ℝ) ^ 3 * beukersIntegral n =
      (A : ℝ) * zetaThree + (B : ℝ) := by
  obtain ⟨a, b, hab⟩ := h.linear_int n
  refine ⟨b * (denominator n : ℤ) ^ 3, a, ?_⟩
  calc
    (denominator n : ℝ) ^ 3 * beukersIntegral n =
        (a : ℝ) + (b : ℝ) * (denominator n : ℝ) ^ 3 * zetaThree := hab
    _ = ((b * (denominator n : ℤ) ^ 3 : ℤ) : ℝ) * zetaThree + (a : ℝ) := by
      push_cast
      ring

/-- An association-only version of the retained upper estimate. -/
theorem upper_bound_normalized (h : RetainedBeukersEndpoints) (n : ℕ) :
    beukersIntegral n ≤ (2 * zetaThree) * (1 / 24 : ℝ) ^ n := by
  calc
    beukersIntegral n ≤ 2 * (1 / 24 : ℝ) ^ n * zetaThree := h.upper_bound n
    _ = (2 * zetaThree) * (1 / 24 : ℝ) ^ n := by ring

end RetainedBeukersEndpoints

end Zeta3Native
