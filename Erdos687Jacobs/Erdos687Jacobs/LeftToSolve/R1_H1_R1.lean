import Mathlib

open Asymptotics Filter
open scoped Topology

namespace Erdos687Jacobs.LeftToSolve

/-- The selected LeftToSolve Erdős 687 endpoint is parameterized by the
problem's covering function Y. The caller supplies the exact Y from the
Erdős 687 statement; this module does not redefine or assume its estimates. -/
variable (Y : ℕ → ℕ)

/-- LeftToSolve R1.H1.R1: the remaining arithmetic estimate
Y(x) = O(x * log(x)^2). This is an open obligation, not proved here. -/
def R1_H1_R1_H1 : Prop :=
  (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ))

/-- Parent endpoint R1.H1: an estimate with an arbitrary fixed
nonnegative log-log exponent. -/
def R1_H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ) *
        Real.log (Real.log x) ^ C)

/-- The child-to-parent transfer supplied by LeftToSolve.
The child estimate is the stronger case C = 0. -/
def R1_H1_R1_H2 : Prop :=
  R1_H1_R1_H1 Y → R1_H1 Y

lemma transfer_is_proved :
    R1_H1_R1_H2 Y := by
  intro hY
  refine ⟨0, le_rfl, ?_⟩
  simpa using hY

/-- The exact reduction main theorem: the open child H1 and proved transfer
H2 imply the parent H1. -/
theorem main :
    R1_H1_R1_H1 Y →
      R1_H1_R1_H2 Y →
        R1_H1 Y := by
  intro h1 h2
  exact h2 h1

/-- LeftToSolve R1.H1.R1 parent reduction: its analytic H2 says every
fixed log-log power is absorbed by any positive additional log power. -/
def R1_H1_Analytic_H2 : Prop :=
  ∀ C ε : ℝ, 0 < ε →
    (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ) *
      Real.log (Real.log x) ^ C)
      =O[atTop] (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 + ε))

/-- Lean 4.33 port of the published LeftToSolve analytic comparison proof. -/
theorem analytic_H2 :
    R1_H1_Analytic_H2 := by
  intro C ε hε
  have hlog : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop C hε).comp_tendsto hlog
  refine ((isBigO_refl
    (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ)) atTop).mul
    hsmall.isBigO).congr' EventuallyEq.rfl ?_
  filter_upwards [hlog.eventually_ge_atTop 0] with x hx
  change ((x : ℝ) * Real.log x ^ (2 : ℝ)) *
    Real.log x ^ ε = _
  rw [mul_assoc, ← Real.rpow_add' hx
    (by linarith : (2 : ℝ) + ε ≠ 0)]

end Erdos687Jacobs.LeftToSolve
