import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar inequalities for the folded Steklov integral operator.
The operator estimates and endpoint variation identities enter explicitly.
-/

namespace SteklovOdd

/-- The small-interval estimates in §4 give a strict half-gap. -/
theorem resolvent_gap_small {L L₂ S : ℝ}
    (hL : 10 / 3 < L) (hS : S ^ 2 ≤ 2) (h₂ : L₂ ≤ S + 1 / 6) :
    L₂ < L / 2 := by
  have hs : S < 3 / 2 := by
    nlinarith only [hS, sq_nonneg (S - 3 / 2)]
  linarith only [hs, hL, h₂]

/-- The compression estimate in §4 gives the gap on the remaining interval. -/
theorem resolvent_gap_large {a L L₂ P : ℝ}
    (ha : 0 < a) (hL : 20 / 9 < a * L)
    (h₂ : a * L₂ ≤ P / 3) (hP : P < 10 / 3) :
    L₂ < L / 2 := by
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hL, h₂, hP]

/-- The endpoint row estimate for the small-interval case of §4. -/
theorem resolvent_row_small {C K L : ℝ}
    (hC : 0 ≤ C) (hK : K ^ 2 ≤ C ^ 2 + 2 * C + 2)
    (hL : C + 1 < L) :
    K ^ 2 < 3 * L ^ 2 := by
  have h : 0 < (L - (C + 1)) * (L + (C + 1)) :=
    mul_pos (sub_pos.mpr hL) (by linarith only [hC, hL])
  nlinarith only [h, hK, hC, sq_nonneg C]

/-- The endpoint row estimate for the large-interval case of §4. -/
theorem resolvent_row_large {C K L : ℝ}
    (hC : 0 ≤ C) (hC' : C ≤ 9 / 4)
    (hK : K ^ 2 ≤ C ^ 2 + 2 * C + 2) (hL : 2 ≤ L) :
    K ^ 2 < 3 * L ^ 2 := by
  have hc2 : C * C ≤ (9 / 4 : ℝ) * (9 / 4) :=
    mul_self_le_mul_self hC hC'
  nlinarith only [hc2, hC', hK, hL, sq_nonneg (L - 2)]

/-- The spectral gap and the squared endpoint row bound control the
midpoint-centered resolvent coefficient in §5.3. -/
theorem resolvent_coefficient_sq {L L₂ K : ℝ}
    (hL : 0 < L) (h₂ : L₂ < L / 2) (hK : K ^ 2 < 3 * L ^ 2) :
    (L₂ * K / (2 * L * (L - L₂))) ^ 2 < 3 / 4 := by
  have hdiff : 0 < L - L₂ := by linarith only [hL, h₂]
  have hden : 0 < 2 * L * (L - L₂) := mul_pos (by linarith only [hL]) hdiff
  have hgap : L₂ ^ 2 < (L - L₂) ^ 2 := by
    have hpos : 0 < L * (L - 2 * L₂) :=
      mul_pos hL (by linarith only [h₂])
    nlinarith only [hpos]
  have h₁ := mul_le_mul_of_nonneg_right hgap.le (sq_nonneg K)
  have h₃ := mul_lt_mul_of_pos_left hK (pow_pos hdiff 2)
  rw [div_pow, div_lt_iff₀ (pow_pos hden 2)]
  nlinarith only [h₁, h₃]

/-- Strict two-dimensional Cauchy estimate in (8), using the square of
the determinant to avoid square roots and hypotheses on the signs of y,c. -/
theorem resolvent_cauchy {b h c y : ℝ}
    (hb : 0 < b) (hc : c ^ 2 < 3 / 4) (hy : h ^ 2 + y ^ 2 ≤ b ^ 2) :
    0 < b - h / 2 - c * y := by
  have h₁ : 0 < (3 - 4 * c ^ 2) * b ^ 2 :=
    mul_pos (by linarith only [hc]) (pow_pos hb 2)
  have h₂ : 0 ≤ (1 + 4 * c ^ 2) * (b ^ 2 - (h ^ 2 + y ^ 2)) :=
    mul_nonneg (by linarith only [sq_nonneg c]) (sub_nonneg.mpr hy)
  have hid :
      (2 * b - (h + 2 * c * y)) * (2 * b + (h + 2 * c * y)) =
        (3 - 4 * c ^ 2) * b ^ 2 +
        (1 + 4 * c ^ 2) * (b ^ 2 - (h ^ 2 + y ^ 2)) +
        (y - 2 * c * h) ^ 2 := by ring
  have hp : 0 < (2 * b - (h + 2 * c * y)) * (2 * b + (h + 2 * c * y)) := by
    rw [hid]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₁ h₂) (sq_nonneg _)
  by_contra hn
  have hleft : 2 * b - (h + 2 * c * y) ≤ 0 := by linarith only [hn]
  have hright : 0 ≤ 2 * b + (h + 2 * c * y) := by linarith only [hn, hb]
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hleft hright)) hp

/-- Equation (8) from the differentiated endpoint equation and the
lower bound on the resolvent inner product e. -/
theorem resolvent_endpoint_pos {L psi b h u e c y : ℝ}
    (hb : 0 < b) (hh : 0 ≤ h) (hu : u ≤ 1) (hc : c ^ 2 < 3 / 4)
    (hy : h ^ 2 + y ^ 2 ≤ b ^ 2)
    (he : -(c * y) ≤ e) (hrow : L * psi = b - h * u + e) :
    0 < L * psi + h * u / 2 := by
  have hcu := resolvent_cauchy hb hc hy
  have hhu := mul_le_mul_of_nonneg_left hu hh
  linarith only [hcu, hhu, he, hrow]

/-- The sign of the physical eigenvalue's second derivative in (9). -/
theorem resolvent_second_deriv_neg {a u L h psi dd : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hp : 0 < L * psi + h * u / 2)
    (hdd : dd = -u * (h * u + 2 * L * psi) / a) :
    dd < 0 := by
  rw [hdd]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (by linarith only [hp])) ha

end SteklovOdd
