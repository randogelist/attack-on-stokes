import OddZetaConditional.Zeta3RefinedRichardsonBridge

/-!
# Actual Richardson contraction and fixed anchor bounds

This edge uses the previously checked strict Richardson endpoints. A finite
polynomial identity proves contraction of the actual positive error under
doubling, uniformly at every positive order. The two fixed actual anchors
then have an explicit positive gap and a rational upper bound.

No anchored three-order family or local-integrality bridge is constructed
here. In particular, this module does not import or assume the paper-only
cube dilation theorem, a cofinal arithmetic certificate, or irrationality.

PREPARED_SOURCE: this new edge is prepared for assigned-worker intermediate
work-check; no native result or final certification is claimed by this file.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3RichardsonContractionEdge

open Zeta3RichardsonBridge (richardson)

private def lowerEndpoint (x : ℝ) : ℝ :=
  (4 * x - 1) / (15 * x * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2)

private def upperEndpoint (x : ℝ) : ℝ :=
  (16 * x ^ 2 + 31 * x + 16) /
    (15 * x * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2)

private theorem actual_endpoints (n : ℕ) (hn : 1 ≤ n) :
    lowerEndpoint (n : ℝ) < oddZeta 1 - (richardson n : ℝ) ∧
      oddZeta 1 - (richardson n : ℝ) < upperEndpoint (n : ℝ) := by
  exact Zeta3RefinedRichardsonBridge.richardson_error_bounds n hn

/-- The exact endpoint comparison has a nonnegative factored remainder. -/
private theorem upper_double_le (x : ℝ) (hx : 1 ≤ x) :
    upperEndpoint (2 * x) ≤ (71 / 100 : ℝ) * lowerEndpoint x := by
  have hx0 : 0 < x := by linarith only [hx]
  have h1 : 0 < x + 1 := by positivity
  have h2 : 0 < x + 2 := by positivity
  have h2x : 0 < 2 * x := by positivity
  have h21 : 0 < 2 * x + 1 := by positivity
  have h22 : 0 < 2 * x + 2 := by positivity
  have h41 : 0 < 4 * x + 1 := by positivity
  have h421 : 0 < 2 * (2 * x) + 1 := by positivity
  have hidentity :
      (71 / 100 : ℝ) * lowerEndpoint x - upperEndpoint (2 * x) =
        (x - 1) * (14976 * x ^ 2 + 10020 * x + 1884) /
          (6000 * x * (x + 1) ^ 2 * (x + 2) *
            (2 * x + 1) ^ 2 * (4 * x + 1) ^ 2) := by
    dsimp only [lowerEndpoint, upperEndpoint]
    field_simp [hx0.ne', h1.ne', h2.ne', h2x.ne', h21.ne', h22.ne',
      h41.ne', h421.ne'] <;> ring
  have hnonneg : 0 ≤
      (x - 1) * (14976 * x ^ 2 + 10020 * x + 1884) /
        (6000 * x * (x + 1) ^ 2 * (x + 2) *
          (2 * x + 1) ^ 2 * (4 * x + 1) ^ 2) := by
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hx) (by positivity)) (by positivity)
  rw [← hidentity] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- The actual positive Richardson error contracts by a uniform rational
factor under doubling. This is stronger than its quintic upper bound alone. -/
theorem richardson_error_contraction (n : ℕ) (hn : 1 ≤ n) :
    oddZeta 1 - (richardson (2 * n) : ℝ) <
      (71 / 100 : ℝ) * (oddZeta 1 - (richardson n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 1 ≤ 2 * n := by omega
  have hsmall := actual_endpoints n hn
  have hlarge := actual_endpoints (2 * n) hn2
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  calc
    oddZeta 1 - (richardson (2 * n) : ℝ) <
        upperEndpoint (2 * (n : ℝ)) := by
      simpa only [hcast] using hlarge.2
    _ ≤ (71 / 100 : ℝ) * lowerEndpoint (n : ℝ) :=
      upper_double_le (n : ℝ) hnR
    _ < (71 / 100 : ℝ) * (oddZeta 1 - (richardson n : ℝ)) :=
      mul_lt_mul_of_pos_left hsmall.1 (by norm_num)

/-- The actual Richardson values strictly increase along every dyadic step.
No consecutive-order monotonicity statement is used or asserted. -/
theorem richardson_dyadic_increases (n : ℕ) (hn : 1 ≤ n) :
    (richardson n : ℝ) < (richardson (2 * n) : ℝ) := by
  have hpos := Zeta3RefinedRichardsonBridge.richardson_error_pos n hn
  have hcontraction := richardson_error_contraction n hn
  linarith only [hpos, hcontraction]

/-- The first anchor is obtained from the already established first two
actual determinant roots, with no numerical zeta input. -/
theorem richardson_one : richardson 1 = (514504 / 431025 : ℚ) := by
  change ((16 : ℚ) * determinantRoot 3 2 - determinantRoot 3 1) / 15 = _
  rw [Zeta3ReciprocalCubes.determinantRoot_two,
    Zeta3ReciprocalCubes.determinantRoot_one] <;> norm_num

theorem richardson_one_pos : 0 < (richardson 1 : ℝ) := by
  rw [richardson_one] <;> norm_num

/-- The two fixed anchors have a strictly positive gap with an explicit
rational lower bound. Only the strict error endpoints at orders one and
two are needed. -/
theorem richardson_anchor_gap :
    (29 / 54000 : ℝ) < (richardson 2 : ℝ) - (richardson 1 : ℝ) := by
  have h1 := (Zeta3RefinedRichardsonBridge.richardson_error_bounds 1 (by decide)).1
  have h2 := (Zeta3RefinedRichardsonBridge.richardson_error_bounds 2 (by decide)).2
  norm_num at h1 h2
  linarith only [h1, h2]

/-- The second actual anchor is below a fixed rational number. The zeta
upper bound is derived from the accepted refined enclosure at order two. -/
theorem richardson_two_lt : (richardson 2 : ℝ) < 29 / 24 := by
  have hupper := (Zeta3RefinedEnclosureBridge.zeta3_error_bounds 2 (by decide)).2
  norm_num [Zeta3ReciprocalCubes.determinantRoot_two] at hupper
  have hzeta : oddZeta 1 < (29 / 24 : ℝ) := by
    linarith only [hupper]
  have hpos := Zeta3RefinedRichardsonBridge.richardson_error_pos 2 (by decide)
  exact lt_trans (sub_pos.mp hpos) hzeta

end AttackOnZeta.Zeta3RichardsonContractionEdge
