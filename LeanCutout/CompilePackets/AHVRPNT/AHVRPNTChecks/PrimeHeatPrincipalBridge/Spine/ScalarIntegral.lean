import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The scalar integral at an integer endpoint

On the interior of a unit interval starting at n, the fractional part is
x - n. Congruence on the open interval accounts for the jump at n + 1.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open MeasureTheory Set

private theorem scalar_primitive_deriv (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t - 2 * a * Real.log t - a ^ 2 * t⁻¹)
      ((x - a) ^ 2 / x ^ 2) x := by
  have hd := ((hasDerivAt_id' x).sub ((Real.hasDerivAt_log hx).const_mul (2 * a))).sub
    ((hasDerivAt_inv hx).const_mul (a ^ 2))
  refine hd.congr_deriv ?_
  field_simp [hx] <;> ring

private theorem scalar_cell (n : ℕ) (hn : 1 ≤ n) :
    IntervalIntegrable (fun x : ℝ => (Int.fract x) ^ 2 / x ^ 2)
      volume (n : ℝ) ((n : ℝ) + 1) ∧
    (∫ x in (n : ℝ)..((n : ℝ) + 1), (Int.fract x) ^ 2 / x ^ 2) =
      2 - ((n : ℝ) + 1)⁻¹ -
        2 * (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 0 < (n : ℝ) + 1 := add_pos hn' zero_lt_one
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have hne : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), x ≠ 0 := by
    rw [uIcc_of_le hle]
    exact fun _ hx => (hn'.trans_le hx.1).ne'
  have he : EqOn (fun x : ℝ => (Int.fract x) ^ 2 / x ^ 2)
      (fun x : ℝ => (x - (n : ℝ)) ^ 2 / x ^ 2) (uIoo (n : ℝ) ((n : ℝ) + 1)) := by
    rw [uIoo_of_le hle]
    intro x hx
    have hf : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨hx.1.le, hx.2⟩
    simp only [Int.fract, hf, Int.cast_natCast]
  have hi : IntervalIntegrable (fun x : ℝ => (x - (n : ℝ)) ^ 2 / x ^ 2)
      volume (n : ℝ) ((n : ℝ) + 1) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div₀ ?_ ?_ ?_
    · exact (continuousOn_id.sub (continuousOn_const (c := (n : ℝ)))).pow 2
    · exact continuousOn_id.pow 2
    · exact fun x hx => pow_ne_zero 2 (hne x hx)
  refine ⟨(intervalIntegrable_congr_uIoo he).mpr hi, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => scalar_primitive_deriv (n : ℝ) (hne x hx)) hi]
  field_simp [hn'.ne', hn1.ne'] <;> ring

private theorem scalar_integral_aux (N : ℕ) (hN : 1 ≤ N) :
    IntervalIntegrable (fun x : ℝ => (Int.fract x) ^ 2 / x ^ 2) volume 1 (N : ℝ) ∧
    1 + (∫ x in (1 : ℝ)..(N : ℝ), (Int.fract x) ^ 2 / x ^ 2) =
      2 * (N : ℝ) - (harmonic N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ) +
        2 * Real.log (N.factorial : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    constructor
    · rw [Nat.cast_one]
      exact IntervalIntegrable.refl
    · rw [Nat.factorial_one, Nat.cast_one, intervalIntegral.integral_same, Real.log_one]
      norm_num [harmonic]
  | succ n hn ih =>
    obtain ⟨hi, he⟩ := ih
    obtain ⟨hc, hv⟩ := scalar_cell n hn
    have hn1 : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    constructor
    · rw [Nat.cast_add, Nat.cast_one]
      exact hi.trans hc
    · rw [Nat.factorial_succ, Nat.cast_mul, harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Real.log_mul hn1.ne' hf.ne',
        ← intervalIntegral.integral_add_adjacent_intervals hi hc, ← add_assoc, he, hv]
      ring

theorem scalar_intervalIntegrable (N : ℕ) (hN : 1 ≤ N) :
    IntervalIntegrable (fun x : ℝ => (Int.fract x) ^ 2 / x ^ 2) volume 1 (N : ℝ) :=
  (scalar_integral_aux N hN).1

/-- Finite scalar energy before passing to the Stirling limit. -/
theorem scalar_integral (N : ℕ) (hN : 1 ≤ N) :
    1 + (∫ x in (1 : ℝ)..(N : ℝ), (Int.fract x) ^ 2 / x ^ 2) =
      2 * (N : ℝ) - (harmonic N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ) +
        2 * Real.log (N.factorial : ℝ) :=
  (scalar_integral_aux N hN).2

end PrimeRadialHeatIsometry.PrincipalBridge

end
