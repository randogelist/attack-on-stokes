import OddZetaConditional.Zeta3PrimePoleCancellationEdge
import OddZetaConditional.Zeta3RichardsonContractionEdge

/-!
# The actual anchored three-order family

The independent pole-cancellation and actual Richardson-contraction edges
passed both assigned native workers before this bridge was constructed.
The actual fixed anchors now define a rational combination of the unchanged
roots at n, 2*n, and 4*n. Its error is strictly positive and of quintic size.

The final local-integrality theorem is explicitly conditional on the actual
scaled residuals and the anchor data being locally integral. It does not
prove these arithmetic hypotheses. In particular, the paper cube-dilation
theorem is neither imported as an axiom nor asserted as a native result.

PREPARED_SOURCE: this new bridge is prepared for assigned-worker intermediate
work-check. No cofinal arithmetic conclusion or final certification is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3AnchoredArithmeticBridge

open Zeta3RichardsonBridge (richardson)
open Zeta3PrimePoleCancellationEdge (LocallyIntegral)

def anchorA : ℚ := richardson 1

def anchorB : ℚ := richardson 2

def anchorGap : ℚ := anchorB - anchorA

/-- The actual two-anchor operation, using the existing rational Richardson
values. Its raw determinant orders are n, 2*n, and 4*n. -/
def anchoredRoot (n : ℕ) : ℚ :=
  Zeta3PrimePoleCancellationEdge.anchored anchorA anchorB
    (richardson n) (richardson (2 * n))

private theorem anchorA_pos : 0 < (anchorA : ℝ) :=
  Zeta3RichardsonContractionEdge.richardson_one_pos

private theorem anchor_gap_pos : 0 < (anchorB : ℝ) - (anchorA : ℝ) := by
  have h := Zeta3RichardsonContractionEdge.richardson_anchor_gap
  change (29 / 54000 : ℝ) < (anchorB : ℝ) - (anchorA : ℝ) at h
  linarith only [h]

private theorem anchor_gap_ne_zero : anchorB - anchorA ≠ 0 := by
  have h : (0 : ℚ) < anchorB - anchorA := by
    exact_mod_cast anchor_gap_pos
  exact ne_of_gt h

private theorem anchor_ratio_lt :
    (anchorB : ℝ) / ((anchorB : ℝ) - (anchorA : ℝ)) < 2250 := by
  have hgap := Zeta3RichardsonContractionEdge.richardson_anchor_gap
  have hB := Zeta3RichardsonContractionEdge.richardson_two_lt
  change (29 / 54000 : ℝ) < (anchorB : ℝ) - (anchorA : ℝ) at hgap
  change (anchorB : ℝ) < (29 / 24 : ℝ) at hB
  apply (div_lt_iff₀ anchor_gap_pos).2
  linarith only [hgap, hB]

theorem anchoredRoot_cast (n : ℕ) :
    (anchoredRoot n : ℝ) =
      ((anchorB : ℝ) * (richardson n : ℝ) -
        (anchorA : ℝ) * (richardson (2 * n) : ℝ)) /
        ((anchorB : ℝ) - (anchorA : ℝ)) := by
  unfold anchoredRoot Zeta3PrimePoleCancellationEdge.anchored
  push_cast <;> rfl

/-- The first value vanishes by the exact choice of the two anchors. -/
theorem anchoredRoot_one : anchoredRoot 1 = 0 := by
  change (anchorB * anchorA - anchorA * anchorB) / (anchorB - anchorA) = 0
  ring

/-- Exact error identity for the actual anchored family. -/
theorem anchoredRoot_error_identity (n : ℕ) :
    oddZeta 1 - (anchoredRoot n : ℝ) =
      ((anchorB : ℝ) * (oddZeta 1 - (richardson n : ℝ)) -
        (anchorA : ℝ) * (oddZeta 1 - (richardson (2 * n) : ℝ))) /
        ((anchorB : ℝ) - (anchorA : ℝ)) := by
  rw [anchoredRoot_cast]
  have hD := anchor_gap_pos.ne'
  field_simp [hD] <;> ring

/-- Dyadic contraction makes the anchored error strictly larger than the
positive Richardson error. This proves nonvanishing without an arithmetic
residual or irrationality hypothesis. -/
theorem richardson_error_lt_anchoredRoot (n : ℕ) (hn : 1 ≤ n) :
    oddZeta 1 - (richardson n : ℝ) < oddZeta 1 - (anchoredRoot n : ℝ) := by
  rw [anchoredRoot_error_identity]
  apply (lt_div_iff₀ anchor_gap_pos).2
  have hstep := Zeta3RichardsonContractionEdge.richardson_dyadic_increases n hn
  have hprod : 0 < (anchorA : ℝ) *
      ((richardson (2 * n) : ℝ) - (richardson n : ℝ)) :=
    mul_pos anchorA_pos (sub_pos.mpr hstep)
  nlinarith only [hprod]

theorem anchoredRoot_error_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < oddZeta 1 - (anchoredRoot n : ℝ) :=
  lt_trans (Zeta3RefinedRichardsonBridge.richardson_error_pos n hn)
    (richardson_error_lt_anchoredRoot n hn)

/-- A fixed explicit quintic bound holds at every positive order. -/
theorem anchoredRoot_error_lt (n : ℕ) (hn : 1 ≤ n) :
    oddZeta 1 - (anchoredRoot n : ℝ) < 600 / (n : ℝ) ^ 5 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos := Zeta3RefinedRichardsonBridge.richardson_error_pos n hn
  have hpos2 := Zeta3RefinedRichardsonBridge.richardson_error_pos (2 * n) (by omega)
  have hremoved : 0 <
      ((anchorA : ℝ) * (oddZeta 1 - (richardson (2 * n) : ℝ))) /
        ((anchorB : ℝ) - (anchorA : ℝ)) :=
    div_pos (mul_pos anchorA_pos hpos2) anchor_gap_pos
  calc
    oddZeta 1 - (anchoredRoot n : ℝ) =
        ((anchorB : ℝ) / ((anchorB : ℝ) - (anchorA : ℝ))) *
            (oddZeta 1 - (richardson n : ℝ)) -
          ((anchorA : ℝ) * (oddZeta 1 - (richardson (2 * n) : ℝ))) /
            ((anchorB : ℝ) - (anchorA : ℝ)) := by
      rw [anchoredRoot_error_identity]
      ring
    _ < ((anchorB : ℝ) / ((anchorB : ℝ) - (anchorA : ℝ))) *
        (oddZeta 1 - (richardson n : ℝ)) := sub_lt_self _ hremoved
    _ < 2250 * (oddZeta 1 - (richardson n : ℝ)) :=
      mul_lt_mul_of_pos_right anchor_ratio_lt hpos
    _ < 2250 * (4 / (15 * (n : ℝ) ^ 5)) :=
      mul_lt_mul_of_pos_left
        (Zeta3RefinedRichardsonBridge.richardson_error_lt n hn) (by norm_num)
    _ = 600 / (n : ℝ) ^ 5 := by
      field_simp [hnR.ne'] <;> ring

private theorem lower_endpoint_ge (x : ℝ) (hx : 1 ≤ x) :
    1 / (540 * x ^ 5) ≤
      (4 * x - 1) / (15 * x * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have h1 : 0 < x + 1 := by positivity
  have h2 : 0 < x + 2 := by positivity
  have h21 : 0 < 2 * x + 1 := by positivity
  have hidentity :
      (4 * x - 1) / (15 * x * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2) -
        1 / (540 * x ^ 5) =
      (x - 1) * (140 * x ^ 4 + 84 * x ^ 3 + 47 * x ^ 2 + 15 * x + 2) /
        (540 * x ^ 5 * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2) := by
    field_simp [hx0.ne', h1.ne', h2.ne', h21.ne'] <;> ring
  have hnonneg : 0 ≤
      (x - 1) * (140 * x ^ 4 + 84 * x ^ 3 + 47 * x ^ 2 + 15 * x + 2) /
        (540 * x ^ 5 * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2) := by
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hx) (by positivity)) (by positivity)
  rw [← hidentity] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- The positive error has a matching quintic lower bound. -/
theorem anchoredRoot_error_gt (n : ℕ) (hn : 1 ≤ n) :
    1 / (540 * (n : ℝ) ^ 5) < oddZeta 1 - (anchoredRoot n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL := lower_endpoint_ge (n : ℝ) hnR
  have herror := (Zeta3RefinedRichardsonBridge.richardson_error_bounds n hn).1
  exact lt_trans (lt_of_le_of_lt hL herror) (richardson_error_lt_anchoredRoot n hn)

def weightOne : ℚ := -anchorB / (15 * anchorGap)

def weightTwo : ℚ := (16 * anchorB + anchorA) / (15 * anchorGap)

def weightFour : ℚ := -16 * anchorA / (15 * anchorGap)

/-- The anchored readout uses exactly three actual determinant orders. -/
theorem anchoredRoot_raw (n : ℕ) :
    anchoredRoot n =
      weightOne * determinantRoot 3 n +
        weightTwo * determinantRoot 3 (2 * n) +
        weightFour * determinantRoot 3 (4 * n) := by
  have hfour : 2 * (2 * n) = 4 * n := by omega
  have hx : richardson n =
      (16 * determinantRoot 3 (2 * n) - determinantRoot 3 n) / 15 := rfl
  have hy : richardson (2 * n) =
      (16 * determinantRoot 3 (4 * n) - determinantRoot 3 (2 * n)) / 15 := by
    change (16 * determinantRoot 3 (2 * (2 * n)) - determinantRoot 3 (2 * n)) / 15 = _
    rw [hfour]
  unfold anchoredRoot Zeta3PrimePoleCancellationEdge.anchored
  rw [hx, hy]
  dsimp only [weightOne, weightTwo, weightFour, anchorGap]
  field_simp [anchor_gap_ne_zero] <;> ring

/-- The fixed weights preserve the target, cancel its leading quartic
error, and have a zero actual seed. These are constructed identities. -/
theorem weight_identities :
    weightOne + weightTwo + weightFour = 1 ∧
      weightOne + weightTwo / (2 : ℚ) ^ 4 + weightFour / (4 : ℚ) ^ 4 = 0 ∧
      weightOne * determinantRoot 3 1 + weightTwo * determinantRoot 3 2 +
        weightFour * determinantRoot 3 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [weightOne, weightTwo, weightFour, anchorGap]
    field_simp [anchor_gap_ne_zero] <;> ring
  · dsimp only [weightOne, weightTwo, weightFour, anchorGap]
    field_simp [anchor_gap_ne_zero] <;> ring
  · simpa only [Nat.mul_one] using (anchoredRoot_raw 1).symm.trans anchoredRoot_one

/-- CONDITIONAL arithmetic transfer. The actual scaled residuals and the
anchor/inverse-gap data must be supplied as locally integral. This theorem
does not establish the cube-dilation congruences or these hypotheses. -/
theorem anchoredRoot_locallyIntegral_of_residuals {p : ℕ} (hp : Nat.Prime p)
    (hA : LocallyIntegral p anchorA) (hB : LocallyIntegral p anchorB)
    (hInv : LocallyIntegral p anchorGap⁻¹)
    (hu : LocallyIntegral p
      (((p : ℚ) ^ 3 * richardson p - anchorA) / (p : ℚ) ^ 3))
    (hv : LocallyIntegral p
      (((p : ℚ) ^ 3 * richardson (2 * p) - anchorB) / (p : ℚ) ^ 3)) :
    LocallyIntegral p (anchoredRoot p) := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht : (p : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hpQ
  change LocallyIntegral p
    (Zeta3PrimePoleCancellationEdge.anchored anchorA anchorB
      (richardson p) (richardson (2 * p)))
  rw [Zeta3PrimePoleCancellationEdge.anchored_residual_identity
    anchorA anchorB ((p : ℚ) ^ 3) (richardson p) (richardson (2 * p)) ht]
  exact Zeta3PrimePoleCancellationEdge.anchored_locallyIntegral
    hp anchorA anchorB _ _ hA hB hu hv hInv

end AttackOnZeta.Zeta3AnchoredArithmeticBridge
