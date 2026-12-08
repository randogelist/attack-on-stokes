import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_03.DigitBounds_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_04.DigitGrowth_uncompiled
import Mathlib.Tactic.Linarith

/-! Pairwise quantitative supply for KX03. Every bound concerns the actual
full-family codes and their original FRONTDOOR denominator. No new
mathematical assumptions except the explicitly supplied growth contract
in the final lemma. Native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor

/-- Difference of two full-alphabet digit terms is bounded by the maximal
digit term, with no unnecessary factor two. -/
theorem kx01_abs_digit_difference_le_maximal (b : ℕ)
    (c d : FrontdoorCode b 1) (j : ℕ) :
    |variableTerm b d.val j - variableTerm b c.val j| ≤
      variableTerm b (alphabet b 1) j := by
  have hc : variableTerm b c.val j ≤ variableTerm b (alphabet b 1) j := by
    unfold variableTerm
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (c.property j).2) (denom_cast_positive b (j+1)).le
  have hd : variableTerm b d.val j ≤ variableTerm b (alphabet b 1) j := by
    unfold variableTerm
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (d.property j).2) (denom_cast_positive b (j+1)).le
  have hc0 := variableTerm_nonneg b c.val j
  have hd0 := variableTerm_nonneg b d.val j
  exact abs_le.mpr ⟨by linarith only [hc, hd0], by linarith only [hd, hc0]⟩

/-- Same difference expressed as the first-difference scale in KX03. -/
theorem kx01_digit_difference_scale (b : ℕ)
    (c d : FrontdoorCode b 1) (j : ℕ) :
    |variableTerm b d.val j - variableTerm b c.val j| =
      |(d.val j : ℝ) - (c.val j : ℝ)| / (denom b (j+1) : ℝ) := by
  unfold variableTerm
  rw [← sub_div, abs_div, abs_of_nonneg (denom_cast_positive b (j+1)).le]

/-- Summability of the full shifted absolute-difference tail. -/
theorem kx01_difference_tail_summable (b : ℕ) (hb : 2 ≤ b)
    (c d : FrontdoorCode b 1) (n : ℕ) :
    Summable (fun k : ℕ =>
      |variableTerm b d.val (k+n) - variableTerm b c.val (k+n)|) := by
  have hm : Summable (fun k : ℕ => variableTerm b (alphabet b 1) (k+n)) :=
    (summable_nat_add_iff n).2
      (variable_series_summable b hb 1 (alphabet b 1) (kx01_maximal_admissible b hb))
  refine hm.of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact kx01_abs_digit_difference_le_maximal b c d (k+n)

/-- The entire pairwise tail after the first differing index j is bounded
by 2 / (w_(j+1) q_(j+1)), uniformly over full-family code pairs. -/
theorem kx01_difference_tail_bound (b : ℕ) (hb : 2 ≤ b)
    (c d : FrontdoorCode b 1) (j : ℕ) :
    (∑' k : ℕ, |variableTerm b d.val (k+(j+1)) -
      variableTerm b c.val (k+(j+1))|) ≤
      2 / ((weight b 1 (j+1) : ℝ) * (denom b (j+1) : ℝ)) := by
  have hm : Summable (fun k : ℕ => variableTerm b (alphabet b 1) (k+(j+1))) :=
    (summable_nat_add_iff (j+1)).2
      (variable_series_summable b hb 1 (alphabet b 1) (kx01_maximal_admissible b hb))
  calc
    _ ≤ variableTail b (alphabet b 1) (j+1) :=
      hasSum_le (fun k => kx01_abs_digit_difference_le_maximal b c d (k+(j+1)))
        (kx01_difference_tail_summable b hb c d (j+1)).hasSum hm.hasSum
    _ ≤ _ := kx01_digit_bounds_from_frontdoor.tail b hb j

/-- Uniform late-digit decay for the Taylor remainder scale. The full
maximal-digit growth hypothesis suffices for every pair of actual codes. -/
theorem kx01_difference_growth_of_maximal (hGrowth : MaximalDigitGrowth)
    (b N : ℕ) (hb : 2 ≤ b) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ c d : FrontdoorCode b 1,
      (|(d.val j : ℝ) - (c.val j : ℝ)| / (denom b (j+1) : ℝ)) *
        (N : ℝ)^(2*(j+1)) < ε := by
  obtain ⟨J, hJ⟩ := hGrowth b N hb hN ε hε
  refine ⟨J, ?_⟩
  intro j hj c d
  rw [← kx01_digit_difference_scale b c d j]
  exact (mul_le_mul_of_nonneg_right
    (kx01_abs_digit_difference_le_maximal b c d j) (by positivity)).trans_lt (hJ j hj)

end NumberTheory.FrontdoorSpecialisation2.Kings
