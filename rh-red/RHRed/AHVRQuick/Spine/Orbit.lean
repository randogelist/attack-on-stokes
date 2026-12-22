import RHRed.AHVRQuick.Spine.Arithmetic
import RHRed.RadialOrbit

/-!
The orbit and main-term calculations adapt RHRed.RadialOrbit and the compact
New/Endgame/ShortAndEnough.lean by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. See the compact project's NOTICE and LICENSE (Apache 2.0).
We use the single-row identity, and expose an arbitrary finite support bound
in place of the long order. The A08 comparison then loses its factor a.
-/

noncomputable section

namespace RHRed.AHVRQuick

open Finset Parameters Real Data NumberField
open scoped Classical

variable {P : Parameters} (D : Data P)

/-- A10 from orbitRow and the mean of the nominal weights. -/
theorem orbit_remainder : D.remainder = D.a * (#D.thick *
    (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
      #D.tops * primeError P.d 1 D.x₁) := by
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    unfold primeSum
    rw [sum_comm]
    simp only [nominalWeight, div_ite, sub_ite, apply_ite posPart, RHRed.RadialOrbit.orbitRow]
    simp [sum_sub_distrib, sum_add_distrib, re_logDerivMean_one, ← mul_sum, RHRed.Radial.primeError_eq_sum D.a D.logX₁.exp_pos
      D.le_of_hasLogBound, RHRed.Radial.primeError_eq_sum D.a D.logX.exp_pos D.le_of_hasLogBound, ← sum_div]
    field [(HasLogBound.pos D).ne']
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    simp [mainAsk, nominalWeight, apply_ite, log_div, (HasLogBound.pos D).ne', sum_ite, filter_not,
      cast_card_sdiff, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(HasLogBound.pos D).ne']
  simp [asks, main, Data.remainder, sum_sub_distrib]
  ring

/-- Only the two abscissae and the two counts enter the arithmetic sum. -/
def orbitSum (A : ℕ) : ℝ :=
  #D.thick * shell P.d P.N₀ A D.x D.x₁ + #D.tops * baseRow P.d A D.x₁

theorem remainder_from_sum {A : ℕ} (hx : D.x ≤ A) (hy : D.x₁ ≤ A) :
    D.remainder = D.a * orbitSum D A := by
  rw [orbit_remainder, orbitSum, shell_eq P.d P.N₀ D.logX.exp_pos D.logX₁.exp_pos hx hy,
    baseRow_eq P.d D.logX₁.exp_pos hy]

/-- Shortest common integer support permitted by both radial formulas. -/
def supportBound : ℕ := ⌈max D.x D.x₁⌉₊

theorem support_iff (A : ℕ) : supportBound D ≤ A ↔ D.x ≤ A ∧ D.x₁ ≤ A := by
  rw [supportBound, Nat.ceil_le, max_le_iff]

def Cut : Prop := D.m * orbitSum D (supportBound D) ≤ D.f * D.logB ^ 5

/-- A08 is equivalent to a comparison on the common support. Both directions
hold also if the thick set is empty. No division by its cardinality occurs. -/
theorem star_iff_cut : D.m * D.remainder ≤ D.logB ^ 2 * D.budget ↔ Cut D := by
  obtain ⟨hx, hy⟩ := (support_iff D (supportBound D)).mp le_rfl
  have ha : 0 < (D.a : ℝ) := HasLogBound.pos D
  have hbudget : D.logB ^ 2 * D.budget = (D.a : ℝ) * (D.f * D.logB ^ 5) := by
    simp only [Data.budget, Nat.cast_mul]
    ring
  rw [remainder_from_sum D hx hy, Cut, hbudget, mul_left_comm (D.m : ℝ) (D.a : ℝ)]
  exact ⟨fun h => le_of_mul_le_mul_left h ha, fun h => mul_le_mul_of_nonneg_left h ha.le⟩

end RHRed.AHVRQuick
