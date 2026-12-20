import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.ScalarTail
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Slack
import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite upper bound with a vanishing scalar error.
The test uses harmonic numbers, factorials, real logarithms and finitely
many Taylor coefficients. A trial requires no inverse matrix. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

def scalarValue (k : ℕ) : ℝ :=
  2 * (k:ℝ) - (harmonic k : ℝ) - 2 * (k:ℝ) * Real.log (k:ℝ) +
    2 * Real.log (k.factorial : ℝ)

def upperMass (L : ℕ) : ℝ :=
  scalarValue (L+1) + 1 / ((L+1:ℕ):ℝ)

theorem exactMass_le_upperMass (L : ℕ) : exactMass ≤ upperMass L := by
  apply le_of_tendsto scalar_constant_limit
  filter_upwards [eventually_ge_atTop (L+1)] with k hk
  have ht := scalar_finite_tail (m := L+1) (Nat.succ_pos L) hk
  rw [scalar_integral k (by omega),
    scalar_integral (L+1) (Nat.succ_pos L)] at ht
  simpa only [upperMass, scalarValue, one_div] using ht

theorem upperMass_tendsto : Tendsto upperMass atTop (𝓝 exactMass) := by
  have ht := (scalar_constant_limit.add
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, add_zero, upperMass, scalarValue, exactMass] using ht

variable {d : ℕ} {q : Fin d → ℝ} {E : ℝ}

def movingCost (q : Fin d → ℝ) (L : ℕ) : ℝ := finiteCost (upperMass L) q L

def SmallMovingCosts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (q : Fin d → ℝ) (L : ℕ), movingCost q L < ε

theorem finiteCost_le_movingCost (q : Fin d → ℝ) (L : ℕ) :
    finiteCost exactMass q L ≤ movingCost q L := by
  unfold movingCost finiteCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (exactMass_le_upperMass L) le_rfl)
    (mul_nonneg (Nat.cast_nonneg _) (coeffMass_nonneg q)))

theorem movingCost_prefix (hb : BaseBound exactMass) (q : Fin d → ℝ) (L : ℕ) :
    PrefixBound q (movingCost q L) :=
  fun M => (finiteCost_prefix hb q L M).trans (finiteCost_le_movingCost q L)

theorem movingCost_tendsto (ha : BaseEnergy exactMass) (he : Residual q E) :
    Tendsto (movingCost q) atTop (𝓝 E) := by
  have ht := ((upperMass_tendsto.sub (tendsto_const_nhds (x := exactMass))).const_mul
    ((d:ℝ) * coeffMass q))
  have hs := (finiteCost_tendsto ha he).add ht
  rw [sub_self, mul_zero, add_zero] at hs
  apply hs.congr'
  filter_upwards with L
  simp only [movingCost, finiteCost]
  ring

theorem movingCost_lt_iff (ha : BaseEnergy exactMass) (b : ℝ) :
    (∃ (d : ℕ) (q : Fin d → ℝ) (L : ℕ), movingCost q L < b) ↔ hardyDefect < b := by
  constructor
  · rintro ⟨n, x, L, hlt⟩
    exact (hardyDefect_le_finiteCost ha.bound x L).trans_lt
      ((finiteCost_le_movingCost x L).trans_lt hlt)
  · intro h
    obtain ⟨n, x, e, he, hlt⟩ := exists_residual_lt h
    obtain ⟨L, hL⟩ := ((movingCost_tendsto ha he).eventually (gt_mem_nhds hlt)).exists
    exact ⟨n, x, L, hL⟩

theorem smallCosts_of_moving (hs : SmallMovingCosts) : SmallCosts exactMass := by
  intro ε hε
  obtain ⟨n, x, L, hL⟩ := hs ε hε
  exact ⟨n, x, L, (finiteCost_le_movingCost x L).trans_lt hL⟩

theorem moving_iff_energy_and_zero (hb : BaseBound exactMass) :
    SmallMovingCosts ↔ BaseEnergy exactMass ∧ hardyDefect = 0 := by
  constructor
  · exact fun hs => (bounded_costs_iff hb).mp (smallCosts_of_moving hs)
  · rintro ⟨ha, he⟩ ε hε
    exact (movingCost_lt_iff ha ε).mpr (he.trans_lt hε)

end PrimeRadialHeatIsometry.PrincipalBridge

end
