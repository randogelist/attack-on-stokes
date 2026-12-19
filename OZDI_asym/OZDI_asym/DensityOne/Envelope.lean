import OZDI_asym.DensityOne.Cost
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A common growing majorant for the integer parameters of a dyadic shell. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

def shellSize (i : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt i)))

theorem le_shellSize_iff {n i : ℕ} : n ≤ shellSize i ↔ n ^ 16 ≤ i := by
  simp only [shellSize, Nat.le_sqrt', ← pow_mul,
    show (2 * 2 * 2 * 2 : ℕ) = 16 by rfl]

theorem shellSize_pow_le (i : ℕ) : shellSize i ^ 16 ≤ i :=
  le_shellSize_iff.mp le_rfl

theorem shellSize_tendsto : Tendsto shellSize atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (n ^ 16)] with i hi
  exact le_shellSize_iff.mpr hi

/-- The logarithm of s^6 times s^s is at most 7s² once s ≥ 1.
The sixteenth power of s is at most the shell index i. -/
theorem envelope_cost : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
    Real.log ((shellSize i ^ 6 : ℕ) : ℝ) +
      (shellSize i : ℝ) * Real.log (shellSize i) ≤ (i : ℝ) * (a * Real.log 2) := by
  intro a ha
  have hp : 0 < a * Real.log 2 :=
    mul_pos ha (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hs : Tendsto (fun i : ℕ => (shellSize i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp shellSize_tendsto
  filter_upwards [hs.eventually (eventually_ge_atTop (1 : ℝ)),
    hs.eventually (eventually_ge_atTop (7 / (a * Real.log 2)))] with i hi hq
  let s : ℝ := shellSize i
  have h1 : 1 ≤ s := hi
  have h0 : 0 ≤ s := zero_le_one.trans h1
  have h7 : 7 ≤ s * (a * Real.log 2) := (div_le_iff₀ hp).mp hq
  have h16 : s ^ 16 ≤ (i : ℝ) := by
    unfold s
    exact_mod_cast shellSize_pow_le i
  rw [Nat.cast_pow, Real.log_pow, show ((6 : ℕ) : ℝ) = 6 by norm_num]
  calc
    6 * Real.log s + s * Real.log s ≤ 6 * s + s * s :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_self h0) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.log_le_self h0) h0)
    _ ≤ 7 * s ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    _ ≤ s * (a * Real.log 2) * s ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg s)
    _ = s ^ 3 * (a * Real.log 2) := by ring
    _ ≤ (i : ℝ) * (a * Real.log 2) :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ h1 (by decide : (3 : ℕ) ≤ 16)).trans h16) hp.le

end Secondgen.Admission.OZDIAsym.DensityOne

end
