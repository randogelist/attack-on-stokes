import OZDI_asym.LogarithmicDensity.Transfer
import OZDI_asym.LogarithmicDensity.Error

/-!
# Numerical odd-zeta sites and projection costs

The two height estimates are hypotheses about the supplied sequences.
All sums use the positive indices from NumericalDensity.sites.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.LogarithmicDensity

open Filter NumericalDensity
open scoped Classical

def weight (s : ℕ → Prop) (i : ℕ) : ℝ := if s i then 1 else 0

def logLower (s : ℕ → Prop) : ℝ := liminf (mean (weight s)) atTop

def good (i : ℕ) : Prop := Transcendental ℚ (riemannZeta ((2 * i + 3 : ℕ) : ℂ))

def saving (J : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 3 ≤ n then max (1 - J n / ((n : ℝ) * Real.log n)) 0 else 0

def halfSites (J : ℕ → ℝ) (n : ℕ) : Prop :=
  3 ≤ n ∧ J n ≤ ((n : ℝ) * Real.log n) / 2

/-- Prefix estimate after absorbing the height cost into J. -/
def ProjectionBound (J : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 1 - ((sites n).card : ℝ) / n ≤
    J n / ((n : ℝ) * Real.log n) + projectionError n

/-- Projective estimate on the fraction of algebraic values. -/
def HeightBound (D : ℕ → ℕ) (H : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 1 - ((sites n).card : ℝ) / n ≤
    (D n : ℝ) * (H n + Real.sqrt n) / ((n : ℝ) * Real.log n) + projectionError n

/-- Numerical inequality supplied by the KING projection argument. -/
def KingBound (D : ℕ → ℕ) (H J : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (D n : ℝ) * (H n + Real.sqrt n) ≤ J n

theorem projection_of_heights {D : ℕ → ℕ} {H J : ℕ → ℝ}
    (hH : HeightBound D H) (hK : KingBound D H J) : ProjectionBound J := by
  unfold HeightBound at hH
  unfold KingBound at hK
  unfold ProjectionBound
  filter_upwards [hH, hK, eventually_ge_atTop (1 : ℕ)] with n h hn h1
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr h1 : (1 : ℝ) ≤ n)
  exact h.trans (add_le_add
    (div_le_div_of_nonneg_right hn (mul_nonneg (Nat.cast_nonneg n) hl)) le_rfl)

theorem weight_nonneg (s : ℕ → Prop) (i : ℕ) : 0 ≤ weight s i := by
  unfold weight
  split <;> simp

theorem weight_le (s : ℕ → Prop) (i : ℕ) : weight s i ≤ 1 := by
  unfold weight
  split <;> simp

theorem saving_nonneg (J : ℕ → ℝ) (n : ℕ) : 0 ≤ saving J n := by
  unfold saving
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem good_sum (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, weight good i) = ((sites n).card : ℝ) := by
  unfold weight good
  rw [← Finset.sum_filter]
  simp [sites]

theorem saving_prefix {J : ℕ → ℝ} (h : ProjectionBound J) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, saving J n ≤ (∑ i ∈ Finset.Icc 1 n, weight good i) / (n : ℝ) + ε := by
  unfold ProjectionBound at h
  filter_upwards [h, projectionError_le ε hε, eventually_ge_atTop (3 : ℕ)] with n hn he h3
  rw [good_sum, saving, if_pos h3]
  apply max_le
  · linarith only [hn, he]
  · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hε.le

private theorem half_point (J : ℕ → ℝ) (n : ℕ) :
    weight (halfSites J) n ≤ 2 * saving J n := by
  unfold weight
  by_cases h : halfSites J n
  · rw [if_pos h, saving, if_pos h.1]
    have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide : (1 : ℕ) < 3) h.1)
    have hp := mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)
    have hj : J n / ((n : ℝ) * Real.log n) ≤ 1 / 2 := by
      apply (div_le_iff₀ hp).mpr
      linarith only [h.2]
    have hs := le_max_left (1 - J n / ((n : ℝ) * Real.log n)) (0 : ℝ)
    linarith only [hj, hs]
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (saving_nonneg J n)

theorem half_mean (J : ℕ → ℝ) (N : ℕ) :
    mean (weight (halfSites J)) N ≤ 2 * mean (saving J) N := by
  by_cases hz : N = 0
  · subst N
    simp [mean]
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz) : (1 : ℝ) ≤ N)
  unfold mean
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hl
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (half_point J i) (Nat.cast_nonneg i)

end Secondgen.Admission.OZDIAsym.LogarithmicDensity

end
