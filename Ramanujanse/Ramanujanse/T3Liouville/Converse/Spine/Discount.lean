import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-! The discount uses the binary length of the physical cutoff N = n + 1. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace T3Liouville.Converse

def discount (n : ℕ) : ℝ :=
  1 / (⌈Real.sqrt ((1 + Nat.log 2 (n + 1) : ℕ) : ℝ)⌉₊ : ℝ)

theorem discount_pos (n : ℕ) : 0 < discount n := by
  have h : 0 < 1 + Nat.log 2 (n + 1) :=
    Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have hs : 0 < Real.sqrt ((1 + Nat.log 2 (n + 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr h)
  exact one_div_pos.mpr (hs.trans_le (Nat.le_ceil _))

/-- Once n ≥ 2^(m²), the denominator is at least m. -/
theorem discount_tendsto_zero : Tendsto discount atTop (𝓝 0) := by
  let d : ℕ → ℕ := fun n => ⌈Real.sqrt ((1 + Nat.log 2 (n + 1) : ℕ) : ℝ)⌉₊
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (m ^ 2))] with n hn
    have hlog : m ^ 2 ≤ Nat.log 2 (n + 1) :=
      Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) (hn.trans (Nat.le_succ n))
    have hsq : (m : ℝ) ^ 2 ≤ ((1 + Nat.log 2 (n + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (hlog.trans (Nat.le_add_left _ _))
    have hm : (m : ℝ) ≤ (d n : ℝ) :=
      (Real.le_sqrt_of_sq_le hsq).trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hm
  exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hd

theorem discount_small (C : ℝ) : ∀ᶠ n : ℕ in atTop, discount n * C < 1 := by
  have h : Tendsto (fun n => discount n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using discount_tendsto_zero.mul_const C
  exact h.eventually (gt_mem_nhds zero_lt_one)

end T3Liouville.Converse
end
