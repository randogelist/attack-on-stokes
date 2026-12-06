import Frontdoor.GeometryContracts
import Frontdoor.CubicGrowthEdge
import Frontdoor.AlphabetEdge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# FRONTDOOR: finite counts and logarithmic error transfer

The exact count identities are unconditional for the admitted bases `2 ≤ b`.
The asymptotic transfer statements explicitly require summability of the
three named error sequences. This file does not establish those analytic
hypotheses for the clipped weights, and does not assert critical measure.

The indexing agrees with `GeometryContracts`: `prefixCount b s n` counts
the first `n` variable digits, whose ratios and weights have indices `< n`.

Prepared source; no native compilation is asserted by this file.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace NumberTheory.Frontdoor

@[simp] theorem prefixCount_zero (b : ℕ) (s : ℝ) :
    prefixCount b s 0 = 1 := by
  simp [prefixCount]

theorem prefixCount_step (b : ℕ) (s : ℝ) (n : ℕ) :
    prefixCount b s (n + 1) = prefixCount b s n * alphabet b s n := by
  simp only [prefixCount, Finset.prod_range_succ]

theorem prefixCount_cast_step (b : ℕ) (s : ℝ) (n : ℕ) :
    (prefixCount b s (n + 1) : ℝ) =
      (prefixCount b s n : ℝ) * (alphabet b s n : ℝ) := by
  exact_mod_cast prefixCount_step b s n

theorem prefixCount_positive_of_alphabet (b : ℕ) (s : ℝ)
    (hM : ∀ n : ℕ, 0 < alphabet b s n) (n : ℕ) :
    0 < prefixCount b s n := by
  induction n with
  | zero =>
    simpa only [prefixCount_zero] using (by decide : (0 : ℕ) < 1)
  | succ n ih =>
    rw [prefixCount_step]
    exact Nat.mul_pos ih (hM n)

/-- Positivity uses the concrete cutoff, which holds for every real
parameter; no restriction to the unit interval is needed here. -/
theorem prefixCount_positive (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    0 < prefixCount b s n := by
  refine prefixCount_positive_of_alphabet b s ?_ n
  intro j
  exact (by decide : (0 : ℕ) < 2).trans_le
    (alphabet_ge_two_of_cutoff b s j (cubic_cutoff b hb j))

theorem prefixCount_cast_positive (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    (0 : ℝ) < (prefixCount b s n : ℝ) := by
  exact_mod_cast prefixCount_positive b hb s n

theorem two_pow_le_prefixCount (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    2^n ≤ prefixCount b s n := by
  induction n with
  | zero => simp only [pow_zero, prefixCount_zero, le_refl]
  | succ n ih =>
    rw [pow_succ, prefixCount_step]
    exact Nat.mul_le_mul ih
      (alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n))

/-- The binary endpoint has exactly the expected finite prefix counts. -/
theorem prefixCount_parameter_zero (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    prefixCount b 0 n = 2^n := by
  induction n with
  | zero => simp only [prefixCount_zero, pow_zero]
  | succ n ih =>
    rw [prefixCount_step, ih,
      alphabet_zero_of_cutoff b n (cubic_cutoff b hb n), pow_succ]

theorem prefixCount_log_step (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Real.log (prefixCount b s (n + 1) : ℝ) =
      Real.log (prefixCount b s n : ℝ) + Real.log (alphabet b s n : ℝ) := by
  have hM : (0 : ℝ) < (alphabet b s n : ℝ) := by
    have hMN : 0 < alphabet b s n :=
      (by decide : (0 : ℕ) < 2).trans_le
        (alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n))
    exact_mod_cast hMN
  rw [prefixCount_cast_step]
  exact Real.log_mul (ne_of_gt (prefixCount_cast_positive b hb s n))
    (ne_of_gt hM)

theorem prefixCount_log_sum (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Real.log (prefixCount b s n : ℝ) =
      ∑ j ∈ Finset.range n, Real.log (alphabet b s j : ℝ) := by
  induction n with
  | zero => simp only [prefixCount_zero, Nat.cast_one, Real.log_one,
      Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [prefixCount_log_step b hb s n, Finset.sum_range_succ, ih]

theorem denom_log_step (b n : ℕ) :
    Real.log (denom b (n + 1) : ℝ) =
      Real.log (ratio b n : ℝ) + Real.log (denom b n : ℝ) := by
  have hr : (0 : ℝ) < (ratio b n : ℝ) := by
    exact_mod_cast ratio_positive b n
  rw [denom_step_cast]
  exact Real.log_mul (ne_of_gt hr) (ne_of_gt (denom_cast_positive b n))

theorem ratio_log_sum (b n : ℕ) :
    (∑ j ∈ Finset.range n, Real.log (ratio b j : ℝ)) =
      Real.log (denom b n : ℝ) - Real.log (denom b 0 : ℝ) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, denom_log_step]
    ring

/-- Deviation of the logarithmic denominator recurrence from exact cubing. -/
def cubicLogError (b : ℕ) (n : ℕ) : ℝ :=
  Real.log (denom b (n + 1) : ℝ) - 3 * Real.log (denom b n : ℝ)

/-- This includes the ceiling, the polynomial cutoff, and upper clipping.
Its summability is an explicit hypothesis below, not an asserted fact. -/
def weightLogError (b : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  Real.log (weight b s n : ℝ) - exponent s * Real.log (denom b n : ℝ)

/-- Logarithmic loss from the natural-division digit floor. -/
def digitLogError (b : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  Real.log (alphabet b s n : ℝ) + Real.log (weight b s n : ℝ) -
    Real.log (ratio b n : ℝ)

/-- Exact one-step error identity; no asymptotic estimate is used. -/
theorem prefixCount_log_balance_step
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Real.log (prefixCount b s (n + 1) : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b (n + 1) : ℝ) =
      (Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ)) +
      (exponent s / 2) * cubicLogError b n - weightLogError b s n +
      digitLogError b s n := by
  rw [prefixCount_log_step b hb s n]
  unfold cubicLogError weightLogError digitLogError
  rw [denom_log_step b n]
  ring

/-- The critical counting estimate reduces to three finite error sums. -/
theorem prefixCount_log_balance (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ) =
      (exponent s / 2 - 1) * Real.log (denom b 0 : ℝ) +
      (exponent s / 2) * (∑ j ∈ Finset.range n, cubicLogError b j) -
      (∑ j ∈ Finset.range n, weightLogError b s j) +
      (∑ j ∈ Finset.range n, digitLogError b s j) := by
  induction n with
  | zero =>
    simp only [prefixCount_zero, Nat.cast_one, Real.log_one,
      Finset.range_zero, Finset.sum_empty]
    ring
  | succ n ih =>
    rw [prefixCount_log_balance_step b hb s n, ih]
    simp only [Finset.sum_range_succ]
    ring

/-- The limiting correction, used only under the summability hypotheses. -/
def countLogConstant (b : ℕ) (s : ℝ) : ℝ :=
  (exponent s / 2 - 1) * Real.log (denom b 0 : ℝ) +
  (exponent s / 2) * (∑' j : ℕ, cubicLogError b j) -
  (∑' j : ℕ, weightLogError b s j) +
  (∑' j : ℕ, digitLogError b s j)

/-- Summable errors imply convergence of the centered logarithmic count.
The three summability premises are the remaining analytic obligations. -/
theorem prefixCount_log_tendsto_of_summable_errors
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hq : Summable (cubicLogError b))
    (hw : Summable (weightLogError b s))
    (hM : Summable (digitLogError b s)) :
    Tendsto (fun n : ℕ ↦ Real.log (prefixCount b s n : ℝ) -
      (1 - exponent s / 2) * Real.log (denom b n : ℝ))
      atTop (nhds (countLogConstant b s)) := by
  have hq' : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, cubicLogError b j)
      atTop (nhds (∑' j : ℕ, cubicLogError b j)) :=
    hq.hasSum.tendsto_sum_nat
  have hw' : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, weightLogError b s j)
      atTop (nhds (∑' j : ℕ, weightLogError b s j)) :=
    hw.hasSum.tendsto_sum_nat
  have hM' : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, digitLogError b s j)
      atTop (nhds (∑' j : ℕ, digitLogError b s j)) :=
    hM.hasSum.tendsto_sum_nat
  have hc : Tendsto
      (fun _ : ℕ ↦ (exponent s / 2 - 1) * Real.log (denom b 0 : ℝ))
      atTop (nhds ((exponent s / 2 - 1) * Real.log (denom b 0 : ℝ))) :=
    tendsto_const_nhds
  simpa only [prefixCount_log_balance b hb s, countLogConstant] using
    ((hc.add (hq'.const_mul (exponent s / 2))).sub hw').add hM'

theorem prefixCount_normalized_eq_exp (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    (prefixCount b s n : ℝ) / (denom b n : ℝ) ^ (1 - exponent s / 2) =
      Real.exp (Real.log (prefixCount b s n : ℝ) -
        (1 - exponent s / 2) * Real.log (denom b n : ℝ)) := by
  rw [Real.exp_sub, Real.exp_log (prefixCount_cast_positive b hb s n),
    Real.rpow_def_of_pos (denom_cast_positive b n) (1 - exponent s / 2)]
  congr 2 <;> ring

/-- The normalized counts have a strictly positive finite limit once
the three concrete error series are known to be summable. -/
theorem prefixCount_normalized_tendsto_of_summable_errors
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hq : Summable (cubicLogError b))
    (hw : Summable (weightLogError b s))
    (hM : Summable (digitLogError b s)) :
    Tendsto (fun n : ℕ ↦
      (prefixCount b s n : ℝ) / (denom b n : ℝ) ^ (1 - exponent s / 2))
      atTop (nhds (Real.exp (countLogConstant b s))) := by
  have h := (Real.continuous_exp.tendsto (countLogConstant b s)).comp
    (prefixCount_log_tendsto_of_summable_errors b hb s hq hw hM)
  simpa only [prefixCount_normalized_eq_exp b hb s, Function.comp_apply] using h

/-- Concrete count-power bounds ready for the critical-scale bridge.
Summability of the logarithmic errors remains explicit. -/
theorem prefixCount_eventual_power_bounds_of_summable_errors
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hq : Summable (cubicLogError b))
    (hw : Summable (weightLogError b s))
    (hM : Summable (digitLogError b s)) :
    ∃ c C : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      c * (denom b n : ℝ) ^ (1 - exponent s / 2) ≤ (prefixCount b s n : ℝ) ∧
      (prefixCount b s n : ℝ) ≤ C * (denom b n : ℝ) ^ (1 - exponent s / 2) := by
  have h := prefixCount_normalized_tendsto_of_summable_errors b hb s hq hw hM
  have hpos : 0 < Real.exp (countLogConstant b s) := Real.exp_pos _
  have hlo : ∀ᶠ n : ℕ in atTop,
      Real.exp (countLogConstant b s) / 2 <
        (prefixCount b s n : ℝ) / (denom b n : ℝ) ^ (1 - exponent s / 2) :=
    (tendsto_order.1 h).1 _ (by linarith)
  have hhi : ∀ᶠ n : ℕ in atTop,
      (prefixCount b s n : ℝ) / (denom b n : ℝ) ^ (1 - exponent s / 2) <
        2 * Real.exp (countLogConstant b s) :=
    (tendsto_order.1 h).2 _ (by linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlo.and hhi)
  refine ⟨Real.exp (countLogConstant b s) / 2,
    2 * Real.exp (countLogConstant b s), n₀, by positivity, by positivity, ?_⟩
  intro n hn
  have hpower : 0 < (denom b n : ℝ) ^ (1 - exponent s / 2) :=
    Real.rpow_pos_of_pos (denom_cast_positive b n) _
  exact ⟨((lt_div_iff₀ hpower).1 (hn₀ n hn).1).le,
    ((div_lt_iff₀ hpower).1 (hn₀ n hn).2).le⟩

end NumberTheory.Frontdoor
