import Frontdoor.FiniteCoverEdge
import Frontdoor.ConcreteScaleLimit
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# FRONTDOOR: a native upper bound for the critical Hausdorff measure

The explicit finite prefix intervals have total diameter cost exactly
`prefixCount * coverWidth^s`, and their diameters tend to zero. Mathlib's
finite-cover liminf theorem therefore bounds the actual Hausdorff measure
by the concrete positive finite scale limit.

This module proves the upper-measure half only. It imports neither project
research axiom and does not assert lower positivity. Static source
candidate; native verification is separate.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace NumberTheory.Frontdoor

theorem coverWidth_le_two_inv_denom
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    coverWidth b s n ≤ 2 * (denom b n : ℝ)⁻¹ := by
  have hwN : 1 ≤ weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hw : (1 : ℝ) ≤ (weight b s n : ℝ) := by exact_mod_cast hwN
  have hwpos : (0 : ℝ) < (weight b s n : ℝ) := zero_lt_one.trans_le hw
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hprod : (denom b n : ℝ) ≤
      (weight b s n : ℝ) * (denom b n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hq.le
  have hdiv : 2 / ((weight b s n : ℝ) * (denom b n : ℝ)) ≤
      2 / (denom b n : ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hwpos hq) hq).2
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  simpa only [coverWidth, div_eq_mul_inv] using hdiv

theorem coverWidth_tendsto_zero (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    Tendsto (coverWidth b s) atTop (nhds (0 : ℝ)) := by
  have hmajor : Tendsto (fun n : ℕ ↦ 2 * (denom b n : ℝ)⁻¹)
      atTop (nhds (0 : ℝ)) := by
    have h := (summable_denom_rpow_neg b hb 1 (by norm_num)).tendsto_atTop_zero
    simpa only [Real.rpow_neg_one, mul_zero] using h.const_mul (2 : ℝ)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n ↦
      ha.trans_le (coverWidth_positive b hb s n).le
  · intro a ha
    exact ((tendsto_order.1 hmajor).2 a ha).mono fun n hn ↦
      (coverWidth_le_two_inv_denom b hb s n).trans_lt hn

theorem prefixInterval_sum_ediam_rpow
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    (∑ d : PrefixDigits b s n, Metric.ediam (prefixInterval b s n d) ^ s) =
      ENNReal.ofReal ((prefixCount b s n : ℝ) * coverWidth b s n ^ s) := by
  classical
  calc
    (∑ d : PrefixDigits b s n, Metric.ediam (prefixInterval b s n d) ^ s) =
        (prefixCount b s n : ENNReal) * ENNReal.ofReal (coverWidth b s n) ^ s := by
      simp only [prefixInterval_ediam, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, prefixDigits_card]
    _ = ENNReal.ofReal ((prefixCount b s n : ℝ) * coverWidth b s n ^ s) := by
      rw [ENNReal.ofReal_rpow_of_pos (coverWidth_positive b hb s n),
        ENNReal.ofReal_mul (Nat.cast_nonneg (prefixCount b s n)),
        ENNReal.ofReal_natCast]

theorem native_hausdorffMeasure_upper
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    MeasureTheory.Measure.hausdorffMeasure s (H b s) ≤
      ENNReal.ofReal (Real.exp (countLogConstant b s + s * Real.log 2)) := by
  classical
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (coverWidth b s n))
      atTop (nhds (0 : ENNReal)) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (coverWidth_tendsto_zero b hb s)
  have hupper := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    s (H b s) (fun n : ℕ ↦ ENNReal.ofReal (coverWidth b s n)) hr
    (prefixInterval b s)
    (Filter.Eventually.of_forall fun n d ↦ (prefixInterval_ediam b s n d).le)
    (Filter.Eventually.of_forall fun n ↦ H_subset_prefixIntervals b hb s hs.le ht.le n)
  have hcost : Tendsto
      (fun n : ℕ ↦ ∑ d : PrefixDigits b s n,
        Metric.ediam (prefixInterval b s n d) ^ s)
      atTop (nhds (ENNReal.ofReal
        (Real.exp (countLogConstant b s + s * Real.log 2)))) := by
    have hreal := (concrete_scale_product_limit b hb s hs ht).1
    have h := ENNReal.tendsto_ofReal hreal
    simpa only [prefixInterval_sum_ediam_rpow b hb s] using h
  exact hupper.trans_eq hcost.liminf_eq

theorem native_hausdorffMeasure_finite
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    MeasureTheory.Measure.hausdorffMeasure s (H b s) < ⊤ :=
  (native_hausdorffMeasure_upper b hb s hs ht).trans_lt ENNReal.ofReal_lt_top

end NumberTheory.Frontdoor
