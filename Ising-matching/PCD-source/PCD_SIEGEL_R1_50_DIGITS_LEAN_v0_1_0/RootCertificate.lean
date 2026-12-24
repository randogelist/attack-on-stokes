import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fifty decimal places for the radius-one polynomial endpoint

The real number below is defined independently of the decimal certificate: it
is the unique root in `[0,1]` of `3 * (1-p)^6 = 1`.

The proved enclosure certifies the finite-volume endpoint. It does not assert
that this number is the infinite-volume FK critical threshold `p_c(3,2)`.
All numerical inequalities are proved by `norm_num`, with kernel-checked proof
terms; no native decision procedure or additional axiom is used.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace PCD.SiegelEndpoint

/-- Integer encoding of the nearest decimal with 50 places. -/
def N : ℕ := 16731682234439568039121363749116424333793795210633

/-- Decimal scale. -/
def D : ℕ := 10 ^ 50

noncomputable def rounded : ℝ := (N : ℝ) / (D : ℝ)
noncomputable def lower : ℝ := (2 * (N : ℝ) - 1) / (2 * (D : ℝ))
noncomputable def upper : ℝ := (2 * (N : ℝ) + 1) / (2 * (D : ℝ))

/-- A root exists in the full unit interval, before any decimal is specified. -/
theorem exists_endpoint :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, 3 * (1 - p) ^ 6 = 1 := by
  have hc : Continuous (fun p : ℝ => 3 * (1 - p) ^ 6) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow 6)
  exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (by norm_num : (1 : ℝ) ∈ Set.Icc
      (3 * (1 - (1 : ℝ)) ^ 6) (3 * (1 - (0 : ℝ)) ^ 6))

/-- Canonical endpoint, chosen on `[0,1]`, not from the desired digit interval. -/
noncomputable def endpoint : ℝ := Classical.choose exists_endpoint

theorem endpoint_mem_unit : endpoint ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec exists_endpoint).1

theorem endpoint_spec : 3 * (1 - endpoint) ^ 6 = 1 :=
  (Classical.choose_spec exists_endpoint).2

/-- The polynomial has only one root in the physical unit interval. -/
theorem endpoint_unique {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (heq : 3 * (1 - p) ^ 6 = 1) : p = endpoint := by
  have hpow : (1 - p) ^ 6 = (1 - endpoint) ^ 6 := by
    linarith [endpoint_spec]
  have hone : 1 - p = 1 - endpoint :=
    (pow_left_inj₀ (by linarith [hp.2] : 0 ≤ 1 - p)
      (by linarith [endpoint_mem_unit.2] : 0 ≤ 1 - endpoint)
      (by norm_num : (6 : ℕ) ≠ 0)).mp hpow
  linarith

theorem lower_mem_unit : lower ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [lower, N, D]

theorem upper_mem_unit : upper ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [upper, N, D]

/-- Exact rational sign, proving the root lies to the right. -/
theorem lower_polynomial_sign : 1 < 3 * (1 - lower) ^ 6 := by
  norm_num [lower, N, D]

/-- Exact rational sign, proving the root lies to the left. -/
theorem upper_polynomial_sign : 3 * (1 - upper) ^ 6 < 1 := by
  norm_num [upper, N, D]

theorem endpoint_lower : lower < endpoint := by
  by_contra h
  have hle : endpoint ≤ lower := le_of_not_gt h
  have hpow : (1 - lower) ^ 6 ≤ (1 - endpoint) ^ 6 :=
    pow_le_pow_left₀ (by linarith [lower_mem_unit.2] : 0 ≤ 1 - lower)
      (by linarith : 1 - lower ≤ 1 - endpoint) 6
  have hs := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)
  rw [endpoint_spec] at hs
  exact (not_le_of_gt lower_polynomial_sign) hs

theorem endpoint_upper : endpoint < upper := by
  by_contra h
  have hle : upper ≤ endpoint := le_of_not_gt h
  have hpow : (1 - endpoint) ^ 6 ≤ (1 - upper) ^ 6 :=
    pow_le_pow_left₀
      (by linarith [endpoint_mem_unit.2] : 0 ≤ 1 - endpoint)
      (by linarith : 1 - endpoint ≤ 1 - upper) 6
  have hs := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)
  rw [endpoint_spec] at hs
  exact (not_le_of_gt upper_polynomial_sign) hs

theorem endpoint_enclosure : endpoint ∈ Set.Ioo lower upper :=
  ⟨endpoint_lower, endpoint_upper⟩

/-- Error less than half a unit in the 50th decimal place. -/
theorem fifty_decimal_places :
    |endpoint - rounded| < 1 / (2 * (D : ℝ)) := by
  have hl : lower = rounded - 1 / (2 * (D : ℝ)) := by
    norm_num [lower, rounded, N, D]
  have hu : upper = rounded + 1 / (2 * (D : ℝ)) := by
    norm_num [upper, rounded, N, D]
  have hlo := endpoint_lower
  have hhi := endpoint_upper
  rw [hl] at hlo
  rw [hu] at hhi
  rw [abs_lt]
  constructor <;> linarith

/-- The displayed decimal is exact as a rational number. -/
theorem displayed_decimal :
    rounded = 0.16731682234439568039121363749116424333793795210633 := by
  norm_num [rounded, N, D]

/-- Public theorem with no package-local notation needed to read the result. -/
theorem endpoint_50_decimal_certificate :
    |endpoint -
      0.16731682234439568039121363749116424333793795210633| <
        1 / (2 * (10 : ℝ) ^ 50) := by
  simpa only [displayed_decimal, D, Nat.cast_pow, Nat.cast_ofNat]
    using fifty_decimal_places

#print axioms endpoint_spec
#print axioms endpoint_unique
#print axioms endpoint_enclosure
#print axioms fifty_decimal_places
#print axioms endpoint_50_decimal_certificate

end PCD.SiegelEndpoint
