import CollatzDeltaOne.StrongestBound.Spine.Adaptive
import CollatzDeltaOne.StrongestBound.Spine.Nested
import CollatzDeltaOne.StrongestBound.Spine.Calendar
import CollatzDeltaOne.StrongestBound.Spine.Transfer

/-!
Numerical density transfer. The physical construction and the two
density laws remain explicit inputs. These declarations are uncompiled.
-/
namespace CollatzDeltaOne.StrongestBound
open Schedule
set_option exponentiation.threshold 100000

/-- A version using only the ordinary shell estimate. -/
theorem ordinary {δ : ℝ} (a : Construction) (hd : HasDensity δ)
    (hu : ShellUpper false δ) :
    HasDensity δ ∧ halfQuote.val < δ := by
  have hp : 0 < logCeil.val := Quote.positive logCeil (by decide +kernel) (by decide +kernel)
  have he : shellLower.val ≤ δ * (logCeil.val / 2) := shellTransfer a hu
  exact ⟨hd, lt_of_mul_lt_mul_right (halfComparison.trans_le he)
    (div_nonneg hp.le (by norm_num))⟩

/-- Selected centered endpoint with the exact decimal and binary floors. -/
theorem main {δ : ℝ} (a : Construction) (hd : HasDensity δ)
    (hu : ShellUpper true δ) :
    HasDensity δ ∧
    (243322483044101087644460 : ℝ) / 10^14598 < δ ∧ (1 : ℝ) / 2^48416 < δ := by
  have hp : 0 < logCeil.val := Quote.positive logCeil (by decide +kernel) (by decide +kernel)
  have he : shellLower.val ≤ δ * (logCeil.val / 4) := shellTransfer a hu
  have h : decimalQuote.val < δ :=
    lt_of_mul_lt_mul_right (strictComparison.trans_le he) (div_nonneg hp.le (by norm_num))
  refine ⟨hd, ?_, ?_⟩
  · simpa only [decimalQuote, Quote.val, Nat.cast_pow, Nat.cast_ofNat] using h
  · simpa only [binaryQuote, Quote.val, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      binary_lt_decimal.trans h

/-- Once the project progression identity is supplied, the zero limit
reduces to the root at one. -/
theorem positiveRoot {δ : ℝ} (a : Construction) (hd : HasDensity δ)
    (hu : ShellUpper true δ) :
    δ^2 * (1 - δ) = 0 ↔ δ = 1 := by
  have h := (main a hd hu).2.2
  have hp : 0 < δ := lt_trans (by positivity) h
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hp.ne'), sub_eq_zero, eq_comm]

end CollatzDeltaOne.StrongestBound
