import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_06.PairwiseDigitBounds_uncompiled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! KX01 relative-tail handoff to KX03. This is a separate prepared source
module. The two submitted KX01 targets and their import closures are unchanged.
All conclusions follow from the full alphabet and distinct natural digits. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor

/-- Distinct integer digits have absolute difference at least one. -/
theorem kx01_distinct_digit_abs_ge_one (b : ℕ)
    (c d : FrontdoorCode b 1) (j : ℕ) (hne : c.val j ≠ d.val j) :
    (1 : ℝ) ≤ |(d.val j : ℝ) - (c.val j : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hN : c.val j + 1 ≤ d.val j := by omega
    have hR : (c.val j : ℝ) + 1 ≤ (d.val j : ℝ) := by exact_mod_cast hN
    have hpos : 0 ≤ (d.val j : ℝ) - (c.val j : ℝ) := by linarith only [hR]
    rw [abs_of_nonneg hpos]
    linarith only [hR]
  · have hN : d.val j + 1 ≤ c.val j := by omega
    have hR : (d.val j : ℝ) + 1 ≤ (c.val j : ℝ) := by exact_mod_cast hN
    have hneg : (d.val j : ℝ) - (c.val j : ℝ) ≤ 0 := by linarith only [hR]
    rw [abs_of_nonpos hneg]
    linarith only [hR]

/-- The absolute digit difference dominates one inverse denominator. -/
theorem kx01_distinct_digit_inv_denom_le (b : ℕ)
    (c d : FrontdoorCode b 1) (j : ℕ) (hne : c.val j ≠ d.val j) :
    1 / (denom b (j+1) : ℝ) ≤
      |variableTerm b d.val j - variableTerm b c.val j| := by
  rw [kx01_digit_difference_scale b c d j]
  exact div_le_div_of_nonneg_right
    (kx01_distinct_digit_abs_ge_one b c d j hne) (denom_cast_positive b (j+1)).le

/-- The entire absolute tail after a differing digit is small RELATIVE to
the contribution of that digit, not just small in absolute units. This
is the exact estimate used in KX03's linear and Taylor bridge. -/
theorem kx01_relative_difference_tail_bound (b : ℕ) (hb : 2 ≤ b)
    (c d : FrontdoorCode b 1) (j : ℕ) (hne : c.val j ≠ d.val j) :
    (∑' k : ℕ, |variableTerm b d.val (k+(j+1)) -
      variableTerm b c.val (k+(j+1))|) ≤
      (2 / (weight b 1 (j+1) : ℝ)) *
        |variableTerm b d.val j - variableTerm b c.val j| := by
  calc
    _ ≤ 2 / ((weight b 1 (j+1) : ℝ) * (denom b (j+1) : ℝ)) :=
      kx01_difference_tail_bound b hb c d j
    _ = (2 / (weight b 1 (j+1) : ℝ)) *
          (1 / (denom b (j+1) : ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv, one_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (kx01_distinct_digit_inv_denom_le b c d j hne) (by positivity)

/-- The next full-family weight is at least sixteen even at the initial
zero-indexed digit. Thus three times the absolute tail is at most half
the leading digit scale. The factor three matches KX02's relative band. -/
theorem kx01_three_tail_le_half_digit (b : ℕ) (hb : 2 ≤ b)
    (c d : FrontdoorCode b 1) (j : ℕ) (hne : c.val j ≠ d.val j) :
    3 * (∑' k : ℕ, |variableTerm b d.val (k+(j+1)) -
      variableTerm b c.val (k+(j+1))|) ≤
      (1 / 2 : ℝ) * |variableTerm b d.val j - variableTerm b c.val j| := by
  have hwN : (16 : ℕ) ≤ weight b 1 (j+1) := by
    calc
      16 = 4^2 := by decide
      _ ≤ ((j+1)+3)^2 := by
        exact Nat.pow_le_pow_left (by omega : (4 : ℕ) ≤ (j+1)+3) 2
      _ ≤ _ := kx01_digit_bounds_from_frontdoor.cutoff b hb (j+1)
  have hw : (16 : ℝ) ≤ (weight b 1 (j+1) : ℝ) := by exact_mod_cast hwN
  have hwp : (0 : ℝ) < (weight b 1 (j+1) : ℝ) := by linarith only [hw]
  have hratio : (2 : ℝ) / (weight b 1 (j+1) : ℝ) ≤ 1 / 8 := by
    apply (div_le_iff₀ hwp).2
    linarith only [hw]
  let D : ℝ := |variableTerm b d.val j - variableTerm b c.val j|
  have hD : 0 ≤ D := abs_nonneg _
  have ht := (kx01_relative_difference_tail_bound b hb c d j hne).trans
    (mul_le_mul_of_nonneg_right hratio hD)
  calc
    _ ≤ 3 * ((1 / 8 : ℝ) * D) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = (3 / 8 : ℝ) * D := by ring
    _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right (by norm_num) hD

end NumberTheory.FrontdoorSpecialisation2.Kings
