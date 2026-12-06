import Frontdoor.CountingEdge
import Frontdoor.ScaleBalanceEdge

/-!
# FRONTDOOR: the normalized scale quantity has a positive limit

The exact logarithmic identity isolates the centered prefix count and the
single current weight error. Summability of the three named error sequences
makes the centered count converge and the current weight error tend to zero.
Exponentiating gives an explicit positive limit for the actual quantity
`prefixCount b s n * coverWidth b s n ^ s`.

The three summability premises are retained explicitly. This module imports
neither project research axiom and does not discharge those premises.
Static source candidate; native verification remains pending.
-/

open Filter
open scoped Topology

namespace NumberTheory.Frontdoor

/-- Positivity follows from the actual natural cutoff at every index. -/
theorem coverWidth_positive (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    0 < coverWidth b s n := by
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwN
  unfold coverWidth
  exact div_pos (by norm_num) (mul_pos hw (denom_cast_positive b n))

/-- The logarithm of the defined cover width, with all factors nonzero. -/
theorem coverWidth_log (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Real.log (coverWidth b s n) =
      Real.log 2 - Real.log (weight b s n : ℝ) - Real.log (denom b n : ℝ) := by
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwN
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  rw [coverWidth,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
      (mul_ne_zero (ne_of_gt hw) (ne_of_gt hq)),
    Real.log_mul (ne_of_gt hw) (ne_of_gt hq)]
  ring

/-- Exact identity before taking any limit. The current weight error is
distinct from the partial sum of weight errors in the centered count. -/
theorem scale_product_log_identity
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    Real.log ((prefixCount b s n : ℝ) * coverWidth b s n ^ s) =
      (Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ)) +
      s * Real.log 2 - s * weightLogError b s n := by
  have hN : (0 : ℝ) < (prefixCount b s n : ℝ) :=
    prefixCount_cast_positive b hb s n
  have hD : 0 < coverWidth b s n := coverWidth_positive b hb s n
  have hDs : 0 < coverWidth b s n ^ s := Real.rpow_pos_of_pos hD s
  rw [Real.log_mul (ne_of_gt hN) (ne_of_gt hDs),
    Real.log_rpow hD s, coverWidth_log b hb s n,
    weightLogError, exponent_balance_identity s hs]
  ring

theorem scale_product_eq_exp
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (prefixCount b s n : ℝ) * coverWidth b s n ^ s =
      Real.exp ((Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ)) +
        s * Real.log 2 - s * weightLogError b s n) := by
  have hpos : (0 : ℝ) < (prefixCount b s n : ℝ) * coverWidth b s n ^ s :=
    mul_pos (prefixCount_cast_positive b hb s n)
      (Real.rpow_pos_of_pos (coverWidth_positive b hb s n) s)
  calc
    (prefixCount b s n : ℝ) * coverWidth b s n ^ s =
        Real.exp (Real.log ((prefixCount b s n : ℝ) * coverWidth b s n ^ s)) :=
      (Real.exp_log hpos).symm
    _ = _ := congrArg Real.exp (scale_product_log_identity b hb s hs n)

/-- An explicit finite positive candidate is the actual scale limit under
the three retained logarithmic summability hypotheses. -/
theorem scale_product_tendsto_of_summable_errors
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s)
    (hq : Summable (cubicLogError b))
    (hw : Summable (weightLogError b s))
    (hM : Summable (digitLogError b s)) :
    Tendsto (fun n : ℕ => (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
      atTop (nhds (Real.exp (countLogConstant b s + s * Real.log 2))) := by
  have hcount := prefixCount_log_tendsto_of_summable_errors b hb s hq hw hM
  have hweight : Tendsto (weightLogError b s) atTop (nhds (0 : ℝ)) :=
    hw.tendsto_atTop_zero
  have hconstant : Tendsto (fun _ : ℕ => s * Real.log 2)
      atTop (nhds (s * Real.log 2)) := tendsto_const_nhds
  have hlog : Tendsto (fun n : ℕ =>
      (Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ)) +
      s * Real.log 2 - s * weightLogError b s n)
      atTop (nhds (countLogConstant b s + s * Real.log 2)) := by
    simpa only [mul_zero, sub_zero] using
      (hcount.add hconstant).sub (hweight.const_mul s)
  have h := (Real.continuous_exp.tendsto
    (countLogConstant b s + s * Real.log 2)).comp hlog
  simpa only [scale_product_eq_exp b hb s hs, Function.comp_apply] using h

/-- The limit statement together with its strict positivity. -/
theorem scale_product_tendsto_positive_of_summable_errors
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s)
    (hq : Summable (cubicLogError b))
    (hw : Summable (weightLogError b s))
    (hM : Summable (digitLogError b s)) :
    Tendsto (fun n : ℕ => (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
        atTop (nhds (Real.exp (countLogConstant b s + s * Real.log 2))) ∧
      0 < Real.exp (countLogConstant b s + s * Real.log 2) := by
  exact ⟨scale_product_tendsto_of_summable_errors b hb s hs hq hw hM,
    Real.exp_pos _⟩

end NumberTheory.Frontdoor
