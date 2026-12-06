import Frontdoor.AlphabetEdge
import Frontdoor.DenominatorEdge
import Frontdoor.GeometryContracts

/-!
# FRONTDOOR: weights at indices where the ceiling branch is active

Every clipping conclusion below has two explicit hypotheses at the chosen
index: the polynomial cutoff is at most the ceiling, and the ceiling is at
most half the ratio. No assertion of eventual clipping is made.

On this branch the weight differs from the real power by less than one.
For a nonnegative exponent it lies between the real power and twice that
power, giving matching cover-width bounds with constants one and two.

Static source candidate; no Lean, Lake, or kernel execution was performed.
No additional axiom or analytic hypothesis is introduced.
-/

namespace NumberTheory.Frontdoor

theorem weight_eq_ceil_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    weight b s n = Nat.ceil ((denom b n : ℝ) ^ exponent s) := by
  unfold weight
  rw [max_eq_right hlo, min_eq_right hhi]

theorem weight_lt_rpow_add_one_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    (weight b s n : ℝ) < (denom b n : ℝ) ^ exponent s + 1 := by
  rw [weight_eq_ceil_of_clipping b s n hlo hhi]
  exact Nat.ceil_lt_add_one
    (Real.rpow_nonneg (le_of_lt (denom_cast_positive b n)) (exponent s))

theorem weight_rpow_bounds_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    (denom b n : ℝ) ^ exponent s ≤ (weight b s n : ℝ) ∧
      (weight b s n : ℝ) ≤ (denom b n : ℝ) ^ exponent s + 1 := by
  constructor
  · rw [weight_eq_ceil_of_clipping b s n hlo hhi]
    exact Nat.le_ceil _
  · exact (weight_lt_rpow_add_one_of_clipping b s n hlo hhi).le

theorem weight_rpow_mul_bounds_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hs : 0 ≤ exponent s)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    (denom b n : ℝ) ^ exponent s ≤ (weight b s n : ℝ) ∧
      (weight b s n : ℝ) ≤ 2 * (denom b n : ℝ) ^ exponent s := by
  have hqN : 1 ≤ denom b n := denom_positive b n
  have hq : (1 : ℝ) ≤ (denom b n : ℝ) := by exact_mod_cast hqN
  have hone : (1 : ℝ) ≤ (denom b n : ℝ) ^ exponent s :=
    Real.one_le_rpow hq hs
  have hw := weight_rpow_bounds_of_clipping b s n hlo hhi
  refine ⟨hw.1, ?_⟩
  linarith [hw.2]

theorem denom_rpow_neg_one_add_exponent (b : ℕ) (s : ℝ) (n : ℕ) :
    (denom b n : ℝ) ^ (-(1 + exponent s)) =
      1 / ((denom b n : ℝ) ^ exponent s * (denom b n : ℝ)) := by
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  rw [Real.rpow_neg hq.le, Real.rpow_add hq, Real.rpow_one]
  simp only [one_div, mul_comm]

theorem coverWidth_rpow_bounds_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hs : 0 ≤ exponent s)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    (denom b n : ℝ) ^ (-(1 + exponent s)) ≤ coverWidth b s n ∧
      coverWidth b s n ≤ 2 * (denom b n : ℝ) ^ (-(1 + exponent s)) := by
  have hw := weight_rpow_mul_bounds_of_clipping b s n hs hlo hhi
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hp : (0 : ℝ) < (denom b n : ℝ) ^ exponent s :=
    Real.rpow_pos_of_pos hq (exponent s)
  have hwpos : (0 : ℝ) < (weight b s n : ℝ) := hp.trans_le hw.1
  have hpq : (0 : ℝ) <
      (denom b n : ℝ) ^ exponent s * (denom b n : ℝ) := mul_pos hp hq
  have hwq : (0 : ℝ) <
      (weight b s n : ℝ) * (denom b n : ℝ) := mul_pos hwpos hq
  have hlo' := mul_le_mul_of_nonneg_right hw.1 hq.le
  have hhi' := mul_le_mul_of_nonneg_right hw.2 hq.le
  simp only [denom_rpow_neg_one_add_exponent, coverWidth]
  constructor
  · apply (div_le_div_iff₀ hpq hwq).2
    simpa only [one_mul, mul_assoc] using hhi'
  · calc
      2 / ((weight b s n : ℝ) * (denom b n : ℝ)) ≤
          2 / ((denom b n : ℝ) ^ exponent s * (denom b n : ℝ)) := by
        apply (div_le_div_iff₀ hwq hpq).2
        exact mul_le_mul_of_nonneg_left hlo' (by norm_num)
      _ = 2 * (1 / ((denom b n : ℝ) ^ exponent s * (denom b n : ℝ))) := by
        ring

end NumberTheory.Frontdoor
