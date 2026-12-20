import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar limit from Stirling's formula and the harmonic numbers -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

noncomputable def exactMass : ℝ := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant

/-- The sequence indexed by its upper endpoint. -/
theorem scalar_constant_limit :
    Tendsto (fun n : ℕ =>
      2 * (n : ℝ) - (harmonic n : ℝ) - 2 * (n : ℝ) * Real.log (n : ℝ) +
        2 * Real.log (n.factorial : ℝ)) atTop
      (𝓝 (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)) := by
  have hlog := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h : Tendsto (fun n : ℕ => Real.log 2 + 2 * Real.log (Stirling.stirlingSeq n))
      atTop (𝓝 (Real.log 2 + 2 * Real.log (Real.sqrt Real.pi))) :=
    (hlog.const_mul 2).const_add (Real.log 2)
  have h2 : (2 : ℝ) ≠ 0 := by positivity
  have hpi : Real.log (2 * Real.pi) = Real.log 2 + 2 * Real.log (Real.sqrt Real.pi) := by
    rw [Real.log_mul h2 Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]
    ring
  rw [hpi]
  apply (h.sub Real.tendsto_harmonic_sub_log).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  change Real.log 2 + 2 * Real.log (Stirling.stirlingSeq n) -
    ((harmonic n : ℝ) - Real.log (n : ℝ)) = _
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul h2 hn',
    Real.log_div hn' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- The same limit with the factorial indexed one below the upper endpoint. -/
theorem scalar_constant_limit_succ :
    Tendsto (fun n : ℕ =>
      2 * (n : ℝ) + 2 - (harmonic (n + 1) : ℝ) -
        2 * (n : ℝ) * Real.log ((n : ℝ) + 1) + 2 * Real.log (n.factorial : ℝ)) atTop
      (𝓝 (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)) := by
  apply (scalar_constant_limit.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.log_mul hn hf.ne']
  ring

end PrimeRadialHeatIsometry.PrincipalBridge
