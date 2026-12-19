import OZDI_asym.DensityOne.Envelope
import OZDI_asym.DensityOne.Tests
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The largest degree on a dyadic shell fits the common integer bound. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

def shellDegree (i : ℕ) : ℕ := degreeAt (2 ^ (i + 1))

theorem degreeAt_le_shellDegree {r i : ℕ} (hr : 2 ≤ r) (hi : r ≤ 2 ^ (i + 1)) :
    degreeAt r ≤ shellDegree i := by
  have hr' : 1 < (r : ℝ) := by exact_mod_cast (show 1 < r from hr)
  unfold shellDegree degreeAt
  exact Nat.floor_mono (Real.sqrt_le_sqrt (Real.log_le_log (Real.log_pos hr')
    (Real.log_le_log (zero_lt_one.trans hr') (Nat.cast_le.mpr hi))))

theorem shellDegree_sq_le {i : ℕ} (hi : 1 ≤ i) :
    (shellDegree i : ℝ) ^ 2 ≤ Real.log (i : ℝ) + 1 := by
  have h1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hi' : 0 < (i : ℝ) := zero_lt_one.trans_le h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl : Real.log (Real.log ((2 ^ (i + 1) : ℕ) : ℝ)) ≤ Real.log (i : ℝ) + 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.log (2 * (i : ℝ)) := by
        apply Real.log_le_log (by positivity)
        linarith only [h1, mul_le_mul_of_nonneg_left hu2
          (show 0 ≤ (i : ℝ) + 1 by positivity)]
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) hi'.ne']
        linarith only [hu2]
  have ht : (shellDegree i : ℝ) ≤ Real.sqrt (Real.log (i : ℝ) + 1) := by
    unfold shellDegree degreeAt
    exact (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hl)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2).trans_eq
    (Real.sq_sqrt (add_nonneg (Real.log_nonneg h1) zero_le_one))

private def logAllowance : ℝ := 96 * Real.log 384 + 1

/-- Use the tangent bound for log at 384, leaving a constant independent
of the degree after completing the square. -/
private theorem pattern_log_le (x : ℝ) (hx : 0 ≤ x) :
    96 * (x + 1) * Real.log (x + 2) ≤ x ^ 2 / 2 + logAllowance ^ 2 + logAllowance := by
  have hlog : 96 * Real.log (x + 2) ≤ x / 4 + logAllowance - 1 / 4 := by
    have h := Real.log_le_self (show (0 : ℝ) ≤ (x + 2) / 384 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    unfold logAllowance
    linarith only [h]
  calc
    _ = (x + 1) * (96 * Real.log (x + 2)) := by ring
    _ ≤ (x + 1) * (x / 4 + logAllowance - 1 / 4) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg (x - 2 * logAllowance)]

/-- The same bound can be used for the number of monomials and the
largest product of primes needed to recover low coefficients. -/
theorem shellDegree_bound :
    ∀ᶠ i : ℕ in atTop, ((shellDegree i + 2) ^ 6) ^ (shellDegree i + 1) ≤ shellSize i := by
  have hlog : Tendsto (fun i : ℕ => Real.log (i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlog.eventually_ge_atTop (2 * logAllowance ^ 2 + 2 * logAllowance + 1)] with i hi hlarge
  change 2 * logAllowance ^ 2 + 2 * logAllowance + 1 ≤ Real.log (i : ℝ) at hlarge
  have hi' : 0 < (i : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr hi)
  apply le_shellSize_iff.mpr
  suffices ((((shellDegree i : ℝ) + 2) ^ 6) ^ (shellDegree i + 1)) ^ 16 ≤ (i : ℝ) by
    exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) hi').mp
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  norm_num only [Nat.cast_ofNat]
  calc
    _ = 96 * ((shellDegree i : ℝ) + 1) * Real.log ((shellDegree i : ℝ) + 2) := by ring
    _ ≤ _ := (pattern_log_le _ (Nat.cast_nonneg (shellDegree i))).trans
      (by linarith only [shellDegree_sq_le hi, hlarge])

theorem shellDegree_monomials :
    ∀ᶠ i : ℕ in atTop, ((shellDegree i + 1) ^ 2 + 1) ^ (shellDegree i) ≤ shellSize i := by
  filter_upwards [shellDegree_bound] with i hi
  let t := shellDegree i
  have hbase : (t + 1) ^ 2 + 1 ≤ (t + 2) ^ 6 := by
    calc
      _ ≤ (t + 2) ^ 2 := by nlinarith [Nat.zero_le t]
      _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ t + 2) (by decide : 2 ≤ 6)
  have hp : 1 ≤ (t + 2) ^ 6 := one_le_pow₀ (by omega : 1 ≤ t + 2)
  exact (Nat.pow_le_pow_left hbase t).trans
    ((pow_le_pow_right₀ hp (Nat.le_succ t)).trans hi)

end Secondgen.Admission.OZDIAsym.DensityOne

end
